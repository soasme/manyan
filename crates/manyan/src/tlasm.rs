//! The TLA+ spec manager of docs/tlasm.md, with no `git`: manyan.c's `tl_*`,
//! function by function. A repository is `file://`, `https://` or over SSH,
//! which runs the system's `ssh`. `-test` is the C program's alone.
//!
//! [`Project`] is the library: it prints nothing and ends nothing. It tells an
//! [`Event`] as it does each thing, and fails with an [`Error`], whose
//! `Display` is `manyan`'s words. [`command`] is the command line over it:
//!
//! ```no_run
//! std::process::exit(manyan::tlasm::command(["-sync", "-locked"]).into());
//! ```

mod cli;
mod error;
mod git;
mod workspace;

use std::cmp::Ordering;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::backend::{
    Json, file_name, nearest, package_path, package_url, parse_manifest, string, unpackaged, version_two, workspace_of, write_json,
};
pub use cli::command;
pub use error::{Error, Event, Requirement};
use git::Repo;
use workspace::Workspace;

type Result<T> = std::result::Result<T, Error>;
/// A JSON object's members, in its order.
type Members = Vec<(Vec<u8>, Json)>;
/// What hears each thing done.
type Tell<'a> = dyn FnMut(&Event) + 'a;

/// What the system says of an error, as strerror does.
fn why(e: &io::Error) -> String {
    let text = e.to_string();
    text.split(" (os error").next().unwrap_or(&text).to_owned()
}

/// The text of the manifest or lock at path, None if there is none: one that
/// cannot be read is an error, never taken for none.
/// A manifest or lock from its text.
fn parsed(text: &[u8], what: &str) -> Result<Json> {
    parse_manifest(text, what).map_err(|e| Error::Manifest(e.to_string()))
}

fn read_manifest(path: &str) -> Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(Error::Unreadable { path: path.to_owned(), cause: why(&e) }),
    }
}

/* ------------------------------------------------------------ repositories */

/// The repositories fetched, each once.
#[derive(Default)]
struct Repos(Vec<(String, Repo)>);

impl Repos {
    fn get(&mut self, url: &str) -> Result<&mut Repo> {
        let at = match self.0.iter().position(|(u, _)| u == url) {
            Some(at) => at,
            None => {
                if !url.starts_with("file://") && !url.starts_with("https://") && !git::has_ssh() {
                    let source = source(url);
                    let (host, path) = source.split_once('/').unwrap_or((&source, ""));
                    // a port of ssh's is not one of https's
                    let host = host.rsplit_once(':').filter(|(_, p)| p.bytes().all(|c| c.is_ascii_digit())).map_or(host, |(h, _)| h);
                    return Err(Error::NeedsSsh { url: url.to_owned(), https: format!("https://{host}/{path}") });
                }
                self.0.push((url.to_owned(), Repo::new(url)));
                self.0.len() - 1
            }
        };
        Ok(&mut self.0[at].1)
    }

    /// Each tag and its commit, in the order `git ls-remote` lists them.
    fn tags(&mut self, url: &str) -> Result<Vec<(String, String)>> {
        let Some(refs) = self.get(url)?.refs() else {
            return Err(Error::CannotReach { url: url.to_owned() });
        };
        Ok(refs
            .iter()
            .filter_map(|r| Some((r.name.strip_prefix("refs/tags/")?.to_owned(), r.peeled.as_ref().unwrap_or(&r.id).clone())))
            .collect())
    }

    fn fetch(&mut self, url: &str, commit: &str) -> Result<&mut Repo> {
        let repo = self.get(url)?;
        if !repo.fetch(commit) {
            return Err(Error::NoCommit { url: url.to_owned(), commit: commit.to_owned() });
        }
        Ok(repo)
    }

    /// The regular file at path of commit, or None if there is none.
    fn blob(&mut self, url: &str, commit: &str, path: &str) -> Result<Option<Vec<u8>>> {
        let repo = self.fetch(url, commit)?;
        let cannot = || Err(Error::CannotReadFile { path: path.to_owned(), url: url.to_owned() });
        let Ok(found) = repo.find(commit, path) else {
            return cannot();
        };
        let Some((mode, object)) = found else {
            return Ok(None);
        };
        if Repo::kind(mode) != Repo::FILE_MODE {
            return Err(Error::NotRegular { path: path.to_owned(), url: url.to_owned() });
        }
        match repo.blob(&object) {
            Some(data) => Ok(Some(data)),
            None => cannot(),
        }
    }

    /// The manifest at commit, or None.
    fn manifest(&mut self, url: &str, commit: &str) -> Result<Option<Json>> {
        let text = self.blob(url, commit, "tlasm.json")?;
        text.map(|t| parsed(&t, &format!("tlasm.json of {url}"))).transpose()
    }
}

/* -------------------------------------------------- names, paths, versions */

fn ends(s: &str, end: &str) -> bool {
    s.len() > end.len() && s.ends_with(end)
}

/// The name tlasm_modules holds a package's file under.
fn name_of(path: &str) -> &str {
    std::str::from_utf8(file_name(path.as_bytes())).unwrap_or(path)
}

/// A module's path.
fn module_path(path: &str) -> bool {
    let name = name_of(path);
    package_path(path.as_bytes()) && crate::backend::module_name(name.as_bytes())
}

/// A version tag: v?N(.N(.N)?)?
fn version(s: &str) -> Option<[u64; 3]> {
    let mut v = [0; 3];
    let mut rest = s.strip_prefix('v').unwrap_or(s);
    for part in &mut v {
        let n = rest.bytes().take_while(u8::is_ascii_digit).count();
        if n == 0 || n > 18 {
            return None;
        }
        *part = rest[..n].parse().ok()?;
        rest = &rest[n..];
        if rest.is_empty() {
            return Some(v);
        }
        rest = rest.strip_prefix('.')?;
    }
    None
}

/// Whether v satisfies every comparator of range.
fn in_range(range: &str, v: [u64; 3]) -> Result<bool> {
    let (mut inside, mut lower) = (true, false);
    for word in range.split(' ').filter(|w| !w.is_empty()) {
        let at = word.len() - word.trim_start_matches(['^', '<', '>', '=']).len();
        let (op, number) = word.split_at(at);
        let not_a_range = || Err(Error::NotARange { range: range.to_owned() });
        let Some(x) = version(number) else {
            return not_a_range();
        };
        match op {
            "^" => {
                let up = if x[0] != 0 { [x[0] + 1, 0, 0] } else { [0, x[1] + 1, 0] };
                inside &= v >= x && v < up;
                lower = true;
            }
            "" => {
                inside &= v == x;
                lower = true;
            }
            ">=" => {
                inside &= v >= x;
                lower = true;
            }
            "<" => inside &= v < x,
            _ => return not_a_range(),
        }
    }
    if !lower {
        return Err(Error::NoLowerBound { range: range.to_owned() });
    }
    Ok(inside)
}

/// The source a URL names, the same for its https, ssh and user@host: forms.
fn source(url: &str) -> String {
    let scheme = url.find("://");
    let mut p = scheme.map_or(url, |i| &url[i + 3..]);
    if url.starts_with("file:") {
        p = url;
    } else if let Some(at) = p.find('@').filter(|&at| p.find(['/', ':']).is_none_or(|i| at < i)) {
        p = &p[at + 1..];
    }
    let mut s = if scheme.is_none() { p.replacen(':', "/", 1) } else { p.to_owned() };
    s.truncate(s.trim_end_matches('/').len());
    if s.len() > 4 && s.ends_with(".git") {
        s.truncate(s.len() - 4);
    }
    s
}

/// Whether a part of s, split at /, : and @, starts with -.
fn dashed(s: &str) -> bool {
    let s = s.as_bytes();
    (0..s.len()).any(|i| s[i] == b'-' && (i == 0 || b"/:@".contains(&s[i - 1])))
}

/// An https://, ssh:// or user@host:path URL, or a file:// one from a file.
fn url_taken(url: &str, local: bool) -> bool {
    package_url(url.as_bytes()) && (local || !url.starts_with("file://"))
}

fn is_commit(s: &str) -> bool {
    (s.len() == 40 || s.len() == 64) && s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

/* ------------------------------------------------------------- resolution */

#[derive(Clone, Copy, PartialEq)]
enum How {
    /// A member, taken by path.
    Path,
    Version,
    Tag,
    Commit,
}

impl How {
    fn word(self) -> &'static str {
        match self {
            How::Path => "path",
            How::Version => "version",
            How::Tag => "tag",
            How::Commit => "commit",
        }
    }
}

struct Req {
    name: String,
    git: String,
    how: How,
    spec: String,
    by: String,
    /// The dependency's "modules".
    files: Option<Json>,
    commit: String,
    tag: Option<String>,
    version: [u64; 3],
    /// The member a "path" names.
    member: Option<usize>,
}

/// Whether name may be a dependency's.
fn chars_of_a_name(name: &str) -> bool {
    let chars = |c: u8| c.is_ascii_alphanumeric() || b"_.-".contains(&c);
    name.starts_with(|c: char| c.is_ascii_alphanumeric()) && name.bytes().all(chars)
}

/// The requirement of dependency name, checked.
fn dependency(name: &str, d: &Json, by: &str, local: bool) -> Result<Req> {
    if !chars_of_a_name(name) {
        return Err(Error::BadName { by: by.to_owned(), name: name.to_owned() });
    }
    let given: Vec<How> = [How::Version, How::Tag, How::Commit].into_iter().filter(|h| d.get(h.word().as_bytes()).is_some()).collect();
    let spec = given.first().and_then(|h| d.str(h.word()));
    let (Some(git), [how], Some(spec)) = (d.str("git"), &given[..], spec) else {
        return Err(Error::BadDependency { by: by.to_owned(), name: name.to_owned() });
    };
    if !url_taken(&git, local) {
        return Err(Error::BadUrl { by: by.to_owned(), name: name.to_owned(), url: git });
    }
    if *how == How::Tag && (spec.is_empty() || dashed(&spec) || spec.contains([' ', '\t', '\n', ':'])) {
        return Err(Error::BadTag { by: by.to_owned(), name: name.to_owned(), tag: spec });
    }
    if *how == How::Commit && !is_commit(&spec) {
        return Err(Error::BadCommit { by: by.to_owned(), name: name.to_owned(), commit: spec });
    }
    Ok(Req {
        name: name.to_owned(),
        git,
        how: *how,
        spec,
        by: by.to_owned(),
        files: d.get(b"modules").cloned(),
        commit: String::new(),
        tag: None,
        version: [0; 3],
        member: None,
    })
}

/// The requirements of manifest's table of this key; from is the member whose
/// manifest it is, None for a package's.
fn require(q: &mut Vec<Req>, manifest: &Json, key: &str, by: &str, local: bool, w: &Workspace, from: Option<usize>) -> Result<()> {
    match manifest.get(key.as_bytes()) {
        None => {}
        Some(Json::Object(deps)) => {
            for (name, d) in deps {
                let name = String::from_utf8_lossy(name);
                q.push(match d.get(b"path") {
                    Some(_) => w.path_dependency(from, &name, d, by)?,
                    None => dependency(&name, d, by, local)?,
                });
            }
        }
        Some(_) => return Err(Error::NotAnObject { of: by.to_owned(), key: key.to_owned() }),
    }
    Ok(())
}

/// q's commit: a range's lowest version tag, a tag's or itself.
fn take(repos: &mut Repos, q: &mut Req) -> Result<()> {
    if q.member.is_some() {
        return Ok(()); // the working tree's
    }
    repos.get(&q.git)?;
    match q.how {
        How::Path => {}
        How::Commit => q.commit.clone_from(&q.spec),
        How::Tag => {
            let Some((_, commit)) = repos.tags(&q.git)?.into_iter().find(|(t, _)| *t == q.spec) else {
                return Err(Error::NoTag { name: Some(q.name.clone()), tag: q.spec.clone(), url: q.git.clone() });
            };
            q.commit = commit;
            q.version = version(&q.spec).unwrap_or_default();
            q.tag = Some(q.spec.clone());
        }
        How::Version => {
            for (tag, commit) in repos.tags(&q.git)? {
                let Some(v) = version(&tag) else { continue };
                if !in_range(&q.spec, v)? {
                    continue;
                }
                // of two tags of a version, the one with a v, then the first in byte order
                let lower = q.tag.as_ref().is_none_or(|had| {
                    v.cmp(&q.version).then_with(|| had.starts_with('v').cmp(&tag.starts_with('v'))).then_with(|| tag.cmp(had))
                        == Ordering::Less
                });
                if lower {
                    (q.tag, q.commit, q.version) = (Some(tag), commit, v);
                }
            }
            if q.tag.is_none() {
                return Err(Error::NoVersion { name: q.name.clone(), url: q.git.clone(), range: q.spec.clone() });
            }
        }
    }
    Ok(())
}

#[derive(Default, Clone)]
struct Package {
    name: String,
    git: String,
    commit: String,
    tag: Option<String>,
    files: Vec<String>,
    hash: String,
    text: Vec<Vec<u8>>,
    /// Of a member taken by path: its directory from the root ("." the root),
    /// that as a prefix of paths, and the version its manifest says.
    path: Option<String>,
    dir: String,
    version: Option<String>,
}

fn conflict<T>(q: &[Req], name: &str) -> Result<T> {
    let requirements = q
        .iter()
        .filter(|r| r.name == name)
        .map(|r| Requirement { by: r.by.clone(), how: r.how.word(), spec: r.spec.clone(), git: r.git.clone() })
        .collect();
    Err(Error::Conflict { name: name.to_owned(), requirements })
}

/// Whether a and b are the same JSON, in any order of keys.
fn same(a: Option<&Json>, b: Option<&Json>) -> bool {
    match (a, b) {
        (Some(Json::Null), Some(Json::Null)) => true,
        (Some(Json::Bool(a)), Some(Json::Bool(b))) => a == b,
        (Some(Json::String(a)), Some(Json::String(b))) => a == b,
        (Some(Json::Number(a)), Some(Json::Number(b))) => {
            let n = |x: &[u8]| std::str::from_utf8(x).ok().and_then(|x| x.parse::<f64>().ok());
            n(a) == n(b)
        }
        (Some(Json::Array(a)), Some(Json::Array(b))) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(Some(a), Some(b))),
        (Some(Json::Object(a)), Some(x @ Json::Object(b))) => a.len() == b.len() && a.iter().all(|(k, v)| same(Some(v), x.get(k))),
        _ => false,
    }
}

impl Package {
    /// A module of the package, or another file of its "files".
    fn add_file(&mut self, path: &str) -> Result<()> {
        if !package_path(path.as_bytes()) || (ends(path, ".tla") && !module_path(path)) {
            return Err(Error::NotAFile { package: self.name.clone(), path: path.to_owned() });
        }
        self.files.push(path.to_owned());
        Ok(())
    }

    /// The files it gives: the dependency's "modules", its manifest's, or
    /// those of its modules/ directory or else its root.
    fn list(&mut self, repos: &mut Repos, given: Option<&Json>) -> Result<()> {
        let manifest = match self.path {
            Some(_) => workspace::peek(&self.dir)?,
            None => repos.manifest(&self.git, &self.commit)?,
        };
        let files = manifest.as_ref().and_then(|m| m.get(b"files"));
        let text = |j: &Json| match j {
            Json::String(s) => String::from_utf8_lossy(s).into_owned(),
            _ => String::new(),
        };
        if let Some(given) = given.or_else(|| manifest.as_ref().and_then(|m| m.get(b"modules"))) {
            if let Json::Array(given) = given {
                for path in given.iter().map(text) {
                    if !module_path(&path) {
                        return Err(Error::NotAModule { package: self.name.clone(), path });
                    }
                    self.add_file(&path)?;
                }
            }
        } else if self.path.is_some() {
            let modules = fs::read_dir(format!("{}modules", self.dir));
            let (sub, entries) = match modules {
                Ok(entries) => ("modules/", Some(entries)),
                Err(_) => ("", fs::read_dir(if self.dir.is_empty() { "." } else { &self.dir }).ok()),
            };
            for e in entries.into_iter().flatten().flatten() {
                let Ok(name) = e.file_name().into_string() else {
                    continue;
                };
                let regular = fs::symlink_metadata(format!("{}{sub}{name}", self.dir)).is_ok_and(|m| m.is_file());
                if ends(&name, ".tla") && module_path(&name) && regular {
                    self.add_file(&format!("{sub}{name}"))?;
                }
            }
        } else {
            let repo = repos.fetch(&self.git, &self.commit)?;
            let (dir, names) = match repo.files(&self.commit, Some("modules")) {
                Some(names) => ("modules/", names),
                None => match repo.files(&self.commit, None) {
                    Some(names) => ("", names),
                    None => return Err(Error::CannotList { url: self.git.clone() }),
                },
            };
            for name in names {
                let name = String::from_utf8_lossy(&name);
                if ends(&name, ".tla") && module_path(&name) {
                    self.add_file(&format!("{dir}{name}"))?;
                }
            }
        }
        if self.files.is_empty() {
            return Err(Error::NoModules { package: self.name.clone(), url: self.git.clone() });
        }
        // a package's other files come with it, whatever modules are taken
        if let Some(files) = files {
            let listed: &[Json] = match files {
                Json::Array(a) => a,
                // and a string or an object that is not empty, as manyan.c counts it
                Json::Object(o) if !o.is_empty() => return Err(Error::NotAnOtherFile { package: self.name.clone(), path: String::new() }),
                Json::String(t) if !t.is_empty() => return Err(Error::NotAnOtherFile { package: self.name.clone(), path: String::new() }),
                _ => &[],
            };
            for path in listed.iter().map(text) {
                if !package_path(path.as_bytes()) || ends(&path, ".tla") {
                    return Err(Error::NotAnOtherFile { package: self.name.clone(), path });
                }
                self.add_file(&path)?;
            }
        }
        self.files.sort_by(|a, b| name_of(a).cmp(name_of(b)));
        Ok(())
    }

    fn read_blobs(&mut self, repos: &mut Repos) -> Result<()> {
        self.text.clear();
        if let Some(member) = &self.path {
            for f in &self.files {
                let path = format!("{}{f}", self.dir);
                let regular = fs::symlink_metadata(&path).is_ok_and(|m| m.is_file());
                let Some(data) = regular.then(|| fs::read(&path).ok()).flatten() else {
                    return Err(Error::NotAMemberFile { package: self.name.clone(), file: f.clone(), dir: member.clone() });
                };
                self.text.push(data);
            }
            return Ok(());
        }
        repos.get(&self.git)?;
        for f in &self.files {
            let Some(data) = repos.blob(&self.git, &self.commit, f)? else {
                return Err(Error::MissingFile {
                    package: self.name.clone(),
                    path: f.clone(),
                    url: self.git.clone(),
                    commit: self.commit.clone(),
                });
            };
            self.text.push(data);
        }
        Ok(())
    }

    /// The standard's hash of its files' text.
    fn digest(&self, text: &[Vec<u8>]) -> String {
        let hex = |data: &[u8]| Sha256::digest(data).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let lines: String = self.files.iter().zip(text).map(|(f, t)| format!("{}  {}\n", hex(t), name_of(f))).collect();
        format!("sha256:{}", hex(lines.as_bytes()))
    }
}

/// The packages the manifest's dependencies take (docs/tlasm.md, Resolution).
fn resolve(repos: &mut Repos, w: &Workspace) -> Result<Vec<Package>> {
    let mut q = Vec::new();
    let mut nroot = 0;
    // the root's and its members', dev ones too: no package's dev ones
    for (i, m) in w.members.iter().enumerate() {
        let by = if i == 0 { "the project".to_owned() } else { format!("member {}", m.rel) };
        require(&mut q, &m.manifest, "dependencies", &by, true, w, Some(i))?;
        require(&mut q, &m.manifest, "devDependencies", &by, true, w, Some(i))?;
        if i == 0 {
            nroot = q.len();
        }
    }
    let mut i = 0;
    while i < q.len() {
        let (before, rest) = q.split_at_mut(i);
        let a = &rest[0];
        if before.iter().any(|k| k.name == a.name && source(&k.git) != source(&a.git)) {
            let name = a.name.clone();
            return conflict(&q, &name);
        }
        take(repos, &mut q[i])?;
        let a = &q[i];
        i += 1;
        // a member's are already in
        if a.member.is_some() || q[..i - 1].iter().any(|k| k.name == a.name && k.commit == a.commit) {
            continue;
        }
        let Some(m) = repos.manifest(&a.git, &a.commit)? else {
            continue;
        };
        if let Some(name) = m.str("name").filter(|n| *n != a.name) {
            return Err(Error::OtherName { by: a.by.clone(), name: a.name.clone(), url: a.git.clone(), named: name });
        }
        let by = match &a.tag {
            Some(tag) => format!("{} {tag:.64}", a.name),
            None => format!("{} {:.12}", a.name, a.commit),
        };
        let local = a.git.starts_with("file://");
        require(&mut q, &m, "dependencies", &by, local, w, None)?;
    }
    let mut ps: Vec<Package> = Vec::new();
    for (i, first) in q.iter().enumerate() {
        let name = first.name.as_str();
        if q[..i].iter().any(|k| k.name == name) {
            continue;
        }
        let (mut pin, mut top): (Option<&Req>, Option<&Req>) = (None, None);
        let mut files: Option<&Json> = None;
        for (k, a) in q.iter().enumerate().skip(i).filter(|(_, a)| a.name == name) {
            if a.how != How::Version {
                if pin.is_some_and(|p| p.commit != a.commit) {
                    return conflict(&q, name);
                }
                pin = pin.or(Some(a));
            } else if top.is_none_or(|t| a.version > t.version) {
                top = Some(a);
            }
            match (&a.files, files) {
                (Some(f), None) => files = Some(f),
                (Some(f), Some(had)) if k >= nroot && !same(Some(f), Some(had)) && !(i < nroot && first.files.is_some()) => {
                    return conflict(&q, name);
                }
                _ => {}
            }
        }
        let Some(s) = pin.or(top) else { continue };
        let mut tag = s.tag.clone();
        let named = |a: &&Req| a.name == name;
        if pin.is_some() {
            // of the tags that pin the commit, one whatever the order
            for a in q[i..].iter().filter(named).filter(|a| a.how == How::Tag) {
                if tag.is_none() || a.tag < tag {
                    tag.clone_from(&a.tag);
                }
            }
        }
        match (pin, top) {
            (Some(pin), Some(_)) => {
                // a version tag of the pinned commit that satisfies every range
                let wanted = tag.take();
                for (t, commit) in repos.tags(&pin.git)? {
                    let Some(v) = version(&t) else { continue };
                    if commit != pin.commit || wanted.as_ref().is_some_and(|w| *w != t) {
                        continue;
                    }
                    let mut all = true;
                    for a in q[i..].iter().filter(named).filter(|a| a.how == How::Version) {
                        all &= in_range(&a.spec, v)?;
                    }
                    if all {
                        tag = Some(t);
                        break;
                    }
                }
                if tag.is_none() {
                    return conflict(&q, name);
                }
            }
            (None, Some(top)) => {
                for a in q[i..].iter().filter(named) {
                    if !in_range(&a.spec, top.version)? {
                        return conflict(&q, name);
                    }
                }
            }
            _ => {}
        }
        let mut p = Package { name: name.to_owned(), git: s.git.clone(), commit: s.commit.clone(), tag, ..Package::default() };
        if let Some(i) = s.member {
            let m = &w.members[i];
            (p.path, p.dir, p.version) = (Some(s.spec.clone()), w.dir(&m.rel), m.manifest.str("version"));
        }
        p.list(repos, files)?;
        ps.push(p);
    }
    Ok(ps)
}

/* ------------------------------------------------------ lock and directory */

/// tlasm.lock's packages.
fn locked(lock: Option<&Json>, root: &str) -> Result<Vec<Package>> {
    if let Some(name) = lock.and_then(unpackaged) {
        return Err(Error::NoPackage { name });
    }
    let Some(Json::Object(all)) = lock.and_then(|l| l.get(b"packages")) else {
        return Ok(Vec::new());
    };
    let mut ps = Vec::new();
    for (name, j) in all {
        let name = String::from_utf8_lossy(name).into_owned();
        let bad = || Err(Error::BadLockEntry { name: name.clone() });
        let (Some(hash), Some(Json::Array(files))) = (j.str("hash"), j.get(b"files")) else {
            return bad();
        };
        if hash.len() != 71 {
            return bad();
        }
        let mut p = Package { name: name.clone(), tag: j.str("tag"), hash, ..Package::default() };
        if let Some(path) = j.str("path") {
            if path != "." && !package_path(path.as_bytes()) {
                return bad();
            }
            p.git = format!("path:{path}");
            p.commit.clone_from(&p.git);
            p.dir = if path == "." { root.to_owned() } else { format!("{root}{path}/") };
            (p.path, p.version) = (Some(path), j.str("version"));
        } else {
            let (Some(git), Some(commit)) = (j.str("git"), j.str("commit")) else {
                return bad();
            };
            let hexed = commit.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
            if !url_taken(&git, true) || commit.len() < 40 || !hexed {
                return bad();
            }
            (p.git, p.commit) = (git, commit);
        }
        for f in files {
            match f {
                Json::String(f) => p.add_file(&String::from_utf8_lossy(f))?,
                _ => p.add_file("")?,
            }
        }
        ps.push(p);
    }
    Ok(ps)
}

fn listed(ps: &[Package], file: &[u8]) -> bool {
    ps.iter().any(|p| p.files.iter().any(|f| name_of(f).as_bytes() == file))
}

/// The .tla files of dir.
fn modules_of(dir: &str) -> Vec<Vec<u8>> {
    let names = fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.file_name().as_bytes().to_vec());
    names.filter(|n| n.len() > 4 && n.ends_with(b".tla")).collect()
}

fn shown(dir: &str, file: &[u8]) -> String {
    format!("{dir}/{}", String::from_utf8_lossy(file))
}

fn at(dir: &str, file: &[u8]) -> std::path::PathBuf {
    Path::new(dir).join(OsStr::from_bytes(file))
}

/// What the link tlasm_modules/NAME of a member's file is to be.
fn link_to(member: &str, file: &str) -> String {
    if member == "." { format!("../{file}") } else { format!("../{member}/{file}") }
}

/// Whether dir takes no symlink, so a member's file there is a copy.
fn no_links(dir: &str) -> bool {
    let probe = format!("{dir}/.tlasm-link{}", std::process::id());
    if std::os::unix::fs::symlink("x", &probe).is_err() {
        return true;
    }
    let _ = fs::remove_file(probe);
    false
}

fn is_link(path: &str, target: &str) -> bool {
    fs::read_link(path).is_ok_and(|t| t.as_os_str() == target)
}

fn symlinked(path: &str) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.is_symlink())
}

/// Whether tlasm_modules holds ps's files, each package's of its hash, and no
/// other .tla file: a member's as links, a git package's as files.
fn installed(dir: &str, ps: &[Package]) -> bool {
    modules_of(dir).iter().all(|f| listed(ps, f))
        && ps.iter().all(|p| {
            let text: Option<Vec<_>> = p
                .files
                .iter()
                .map(|f| {
                    let path = format!("{dir}/{}", name_of(f));
                    let placed = match &p.path {
                        Some(member) => is_link(&path, &link_to(member, f)) || (!symlinked(&path) && no_links(dir)),
                        None => !symlinked(&path),
                    };
                    placed.then(|| fs::read(&path).ok()).flatten()
                })
                .collect();
            text.is_some_and(|t| p.digest(&t) == p.hash)
        })
}

/// Where path is written before it is renamed to it: this process's own.
fn staged(path: &str) -> String {
    format!("{path}.tmp{}", std::process::id())
}

/// Writes staged(path), of path's mode, which a failure removes.
fn stage(path: &str, data: &[u8]) -> bool {
    let tmp = staged(path);
    let write = || -> io::Result<()> {
        let mut f = fs::File::create(&tmp)?;
        if let Ok(m) = fs::metadata(path) {
            f.set_permissions(fs::Permissions::from_mode(m.mode() & 0o7777))?;
        }
        f.write_all(data)
    };
    let ok = write().is_ok();
    if !ok {
        let _ = fs::remove_file(&tmp);
    }
    ok
}

/// A symlinked path (a manifest shared by projects) is written through.
fn save_json(path: &str, j: &Json) -> Result<()> {
    let mut text = Vec::new();
    write_json(&mut text, j, 0);
    text.push(b'\n');
    let linked = fs::symlink_metadata(path).is_ok_and(|m| m.is_symlink());
    let real = linked.then(|| fs::canonicalize(path).ok()).flatten().and_then(|p| p.to_str().map(str::to_owned));
    let path = real.as_deref().unwrap_or(path);
    if !stage(path, &text) || fs::rename(staged(path), path).is_err() {
        return Err(Error::CannotWrite { path: path.to_owned() });
    }
    Ok(())
}

/// Makes dir's .tla files those of ps. A file the lock already pinned that had
/// other contents, or one of no package, is told. All the new files are
/// written before one replaces an old.
fn install(dir: &str, ps: &[Package], old: &[Package], current: bool, tell: &mut Tell<'_>) -> Result<()> {
    match fs::create_dir(dir) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(Error::CannotMake { path: dir.to_owned() }),
        _ => {}
    }
    for file in modules_of(dir) {
        let path = at(dir, &file);
        if !fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir()) {
            continue;
        }
        let shown = shown(dir, &file);
        if listed(ps, &file) {
            return Err(Error::IsDirectory { path: shown });
        }
        if let Err(e) = fs::remove_dir(&path) {
            return Err(Error::CannotRemove { path: shown, cause: why(&e) }); // an empty one goes
        }
        if !listed(old, &file) {
            tell(&Event::Removed { path: shown });
        }
    }
    let mut new: Vec<String> = Vec::new();
    for p in ps {
        for (f, text) in p.files.iter().zip(&p.text) {
            let path = format!("{dir}/{}", name_of(f));
            let target = p.path.as_deref().map(|member| link_to(member, f));
            if target.as_ref().is_some_and(|t| is_link(&path, t)) {
                continue;
            }
            let linked = symlinked(&path);
            let had = fs::read(&path).ok();
            let same = had.as_ref() == Some(text);
            let copy = target.is_some() && no_links(dir);
            if same && !linked && (target.is_none() || copy) {
                continue;
            }
            if current && had.is_some() && !same {
                tell(&Event::Restored { path: path.clone() });
            }
            if copy {
                tell(&Event::Copied { path: path.clone(), member: p.path.clone().unwrap_or_default() });
            }
            let written = match &target {
                Some(target) if !copy => {
                    let _ = fs::remove_file(staged(&path));
                    std::os::unix::fs::symlink(target, staged(&path)).is_ok()
                }
                _ => stage(&path, text),
            };
            if !written {
                for done in &new {
                    let _ = fs::remove_file(staged(done));
                }
                return Err(Error::CannotWrite { path });
            }
            new.push(path);
        }
    }
    for path in &new {
        if fs::rename(staged(path), path).is_err() {
            return Err(Error::CannotWrite { path: path.clone() });
        }
    }
    // other files are removed only as the old lock listed them
    for f in old.iter().flat_map(|p| &p.files) {
        let file = name_of(f);
        if ends(file, ".tla") || listed(ps, file.as_bytes()) {
            continue;
        }
        match fs::remove_file(format!("{dir}/{file}")) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => {
                return Err(Error::CannotRemove { path: format!("{dir}/{file}"), cause: why(&e) });
            }
            _ => {}
        }
    }
    for file in modules_of(dir) {
        if listed(ps, &file) {
            continue;
        }
        let shown = shown(dir, &file);
        if let Err(e) = fs::remove_file(at(dir, &file)) {
            return Err(Error::CannotRemove { path: shown, cause: why(&e) });
        }
        if current || !listed(old, &file) {
            tell(&Event::Removed { path: shown });
        }
    }
    Ok(())
}

/// The tag or commit of a package a new lock adds or drops, None if the other
/// lock has it too.
fn changed(p: &Package, other: &[Package]) -> Option<String> {
    if other.iter().any(|o| o.name == p.name && o.commit == p.commit) {
        return None;
    }
    Some(match (&p.path, &p.tag) {
        (Some(path), _) => path.clone(),
        (None, Some(tag)) => format!("{tag:.64}"),
        (None, None) => format!("{:.12}", p.commit),
    })
}

/// The manifest's table of this key, empty if it has none.
fn table(manifest: &Json, key: &str) -> Json {
    manifest.get(key.as_bytes()).cloned().unwrap_or_else(|| Json::Object(Vec::new()))
}

fn size(j: &Json) -> usize {
    match j {
        Json::Object(o) => o.len(),
        Json::Array(a) => a.len(),
        _ => 0,
    }
}

/// docs/tlasm.md, Commands: writes the lock if it is not of the manifest's
/// dependencies (never if frozen, an error if locked), then, to install, makes
/// tlasm_modules match it; and the manifest, if edited.
#[allow(clippy::too_many_arguments)]
fn update(
    repos: &mut Repos,
    w: &Workspace,
    edited: Option<(&str, &Json)>,
    installing: bool,
    mode: Mode,
    tell: &mut Tell<'_>,
) -> Result<()> {
    let (only_locked, frozen) = (mode == Mode::Locked, mode == Mode::Frozen);
    let r = &w.root;
    let manifest = &w.members[0].manifest;
    let (lock_path, dir) = (format!("{r}tlasm.lock"), format!("{r}tlasm_modules"));
    let lock = read_manifest(&lock_path)?.map(|t| parsed(&t, &lock_path)).transpose()?;
    let (deps, dev) = (table(manifest, "dependencies"), table(manifest, "devDependencies"));
    let old = locked(lock.as_ref(), r)?;
    let current = match &lock {
        Some(l) => frozen || (w.locked_as(l) && w.paths_current(repos, &old)?),
        None => false,
    };
    if frozen && lock.is_none() {
        return Err(Error::NoLock);
    }
    // a lock is committed as a manifest is: one it is installed from names a
    // file:// package only where the manifest has a file:// dependency
    let local = w.tables().any(|t| match t {
        Json::Object(o) => o.iter().any(|(_, d)| d.str("git").is_some_and(|g| g.starts_with("file://"))),
        _ => false,
    });
    if current && !local {
        if let Some(p) = old.iter().find(|p| p.git.starts_with("file://")) {
            return Err(Error::Unreachable { name: p.name.clone() });
        }
    }
    if only_locked && !current {
        return Err(if lock.is_some() { Error::OutOfDate } else { Error::NoLock });
    }
    if current && (!installing || installed(&dir, &old)) {
        if let Some((path, manifest)) = edited {
            save_json(path, manifest)?;
        }
        tell(&if installing { Event::UpToDate { packages: old.len() } } else { Event::LockUpToDate });
        return Ok(());
    }
    let mut ps = if current { old.clone() } else { resolve(repos, w)? };
    for i in 0..ps.len() {
        let (before, rest) = ps.split_at_mut(i);
        let p = &mut rest[0];
        if let (false, Some(tag)) = (current, &p.tag) {
            let moved = |o: &&Package| o.tag.as_ref() == Some(tag) && source(&p.git) == source(&o.git) && p.commit != o.commit;
            if let Some(o) = old.iter().find(moved) {
                return Err(Error::TagMoved {
                    package: p.name.clone(),
                    tag: tag.clone(),
                    url: p.git.clone(),
                    from: o.commit.clone(),
                    to: p.commit.clone(),
                });
            }
        }
        p.read_blobs(repos)?;
        let hash = p.digest(&p.text);
        if let Some(member) = p.path.as_ref().filter(|_| current && hash != p.hash) {
            return Err(Error::MemberHash { package: p.name.clone(), dir: member.clone(), locked: p.hash.clone(), found: hash });
        }
        if current && hash != p.hash {
            return Err(Error::Hash {
                package: p.name.clone(),
                url: p.git.clone(),
                commit: p.commit.clone(),
                locked: p.hash.clone(),
                found: hash,
            });
        }
        p.hash = hash;
        // one file name each, on a file system that ignores case too
        for other in before.iter() {
            for f in &p.files {
                let file = name_of(f);
                if other.files.iter().any(|g| name_of(g).eq_ignore_ascii_case(file)) {
                    return Err(Error::SameModule { first: other.name.clone(), second: p.name.clone(), file: file.to_owned() });
                }
            }
        }
        for (a, f) in p.files.iter().enumerate() {
            let file = name_of(f);
            if p.files[..a].iter().any(|g| name_of(g).eq_ignore_ascii_case(file)) {
                return Err(Error::ModuleTwice { package: p.name.clone(), file: file.to_owned() });
            }
        }
    }
    if installing {
        install(&dir, &ps, &old, current, tell)?;
    }
    if !current {
        let mut packages = Vec::new();
        for p in &ps {
            let mut j = match &p.path {
                Some(path) => {
                    let mut j = vec![(b"path".to_vec(), string(path))];
                    j.extend(p.version.as_ref().map(|v| (b"version".to_vec(), string(v))));
                    j
                }
                None => {
                    let mut j = vec![(b"git".to_vec(), string(&p.git)), (b"commit".to_vec(), string(&p.commit))];
                    j.extend(p.tag.as_ref().map(|t| (b"tag".to_vec(), string(t))));
                    j
                }
            };
            j.push((b"files".to_vec(), Json::Array(p.files.iter().map(|f| string(f)).collect())));
            j.push((b"hash".to_vec(), string(&p.hash)));
            packages.push((p.name.clone().into_bytes(), Json::Object(j)));
        }
        let number = if w.workspace { b"2" } else { b"1" };
        let mut new = vec![(b"tlasm".to_vec(), Json::Number(number.to_vec())), (b"requires".to_vec(), deps)];
        if size(&dev) > 0 {
            new.push((b"devRequires".to_vec(), dev));
        }
        let members = w.member_requires();
        if size(&members) > 0 {
            new.push((b"members".to_vec(), members));
        }
        new.push((b"packages".to_vec(), Json::Object(packages)));
        save_json(&lock_path, &Json::Object(new))?;
    }
    if let Some((path, manifest)) = edited {
        save_json(path, manifest)?;
    }
    let packages = ps.len();
    tell(&if installing { Event::Installed { packages } } else { Event::Locked { packages } });
    if !current {
        for p in &old {
            if let Some(at) = changed(p, &ps) {
                tell(&Event::Dropped { name: p.name.clone(), at });
            }
        }
    }
    // what the lock gains, or all of a current one's, as it is installed
    for p in &ps {
        if let Some(at) = changed(p, if current { &[] } else { &old }) {
            tell(&Event::Gained { name: p.name.clone(), at });
        }
    }
    Ok(())
}

/* ---------------------------------------------------------------- commands */

/// The dependency -add writes for url, at tag if given: a version tag's range,
/// another tag, or a commit; and its name, the package's own or the URL's last
/// part.
fn new_dependency(repos: &mut Repos, url: &str, tag: Option<&str>) -> Result<(String, Members)> {
    if !url_taken(url, true) {
        return Err(Error::NotASource { url: url.to_owned() });
    }
    repos.get(url)?;
    let mut commit: Option<String> = None;
    let mut found: Option<String> = None;
    match tag {
        Some(t) if is_commit(t) => commit = Some(t.to_owned()),
        Some(t) => {
            let Some((_, c)) = repos.tags(url)?.into_iter().find(|(name, _)| name == t) else {
                return Err(Error::NoTag { name: None, tag: t.to_owned(), url: url.to_owned() });
            };
            (commit, found) = (Some(c), Some(t.to_owned()));
        }
        None => {
            let mut best = [0; 3];
            for (t, c) in repos.tags(url)? {
                if let Some(v) = version(&t).filter(|v| found.is_none() || *v > best) {
                    (found, commit, best) = (Some(t), Some(c), v);
                }
            }
        }
    }
    let commit = match commit {
        Some(c) => c,
        None => match repos.get(url)?.refs().and_then(|refs| refs.iter().find(|r| r.name == "HEAD")) {
            Some(head) => head.id.clone(),
            None => return Err(Error::CannotReach { url: url.to_owned() }),
        },
    };
    let mut d = vec![(b"git".to_vec(), string(url))];
    d.push(match found {
        Some(t) if version(&t).is_some() => {
            let digits = t.strip_prefix('v').unwrap_or(&t);
            let op = if digits.matches('.').count() >= 2 { "^" } else { ">=" };
            (b"version".to_vec(), string(&format!("{op}{digits}")))
        }
        Some(t) => (b"tag".to_vec(), string(&t)),
        None => (b"commit".to_vec(), string(&commit)),
    });
    let name = repos.manifest(url, &commit)?.and_then(|m| m.str("name")).unwrap_or_else(|| {
        let mut u = url.trim_end_matches('/');
        if u.len() > 4 {
            u = u.strip_suffix(".git").unwrap_or(u);
        }
        u.rsplit(['/', ':']).next().unwrap_or(u).to_owned()
    });
    Ok((name, d))
}

/// The members of manifest's table of this key, which is put there if it has
/// none and `make`.
fn members<'a>(manifest: &'a mut Json, key: &str, make: bool, path: &str) -> Result<Option<&'a mut Members>> {
    if make {
        manifest.entry(key.as_bytes(), Json::Object(Vec::new()));
    }
    if manifest.get(key.as_bytes()).is_none() {
        return Ok(None);
    }
    match manifest.entry(key.as_bytes(), Json::Null) {
        Some(Json::Object(o)) => Ok(Some(o)),
        _ => Err(Error::NotAnObject { of: path.to_owned(), key: key.to_owned() }),
    }
}

/* ----------------------------------------------------------------- library */

/// What `sync` may do with a lock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Rewrite it where it is not of the manifest's dependencies.
    Update,
    /// Fail there (`-locked`).
    Locked,
    /// Install it as it is (`-frozen`).
    Frozen,
}

/// Where a locked package is from.
#[derive(Debug, Clone)]
pub enum Source {
    Git {
        git: String,
        commit: String,
        tag: Option<String>,
    },
    /// A member of the workspace: its directory from the root, and its version.
    Member {
        path: String,
        version: Option<String>,
    },
}

/// A package a project takes, as tlasm.lock records it.
#[derive(Debug, Clone)]
pub struct Locked {
    pub name: String,
    pub source: Source,
    /// The paths of its files where it is from.
    pub files: Vec<String>,
    pub hash: String,
}

/// A directory with a tlasm.json, in a workspace or on its own.
#[derive(Debug, Clone)]
pub struct Project {
    /// The directory whose manifest add and remove edit, and the one that has
    /// the lock: each as messages show it, empty or ending in '/'.
    here: String,
    root: String,
}

impl Project {
    fn at(here: String) -> Result<Project> {
        let root = workspace_of(&here, workspace::peek)?;
        Ok(Project { here, root })
    }

    /// The project of the nearest directory at or above `from`, which is empty
    /// for the current one or ends in '/'.
    pub fn find(from: &str) -> Result<Project> {
        Project::at(nearest(from).ok_or(Error::NoProject)?)
    }

    /// That project, or a new one at `from`, for `add`.
    pub fn find_or_new(from: &str) -> Result<Project> {
        Project::at(nearest(from).unwrap_or_else(|| from.to_owned()))
    }

    fn manifest_path(&self) -> String {
        format!("{}tlasm.json", self.here)
    }

    /// The workspace, and which of its members is here; here's manifest has a
    /// table of dependencies, and of devDependencies if `dev`.
    fn load(&self, dev: bool) -> Result<(Workspace, usize)> {
        let path = self.manifest_path();
        let top = match workspace::peek(&self.root)? {
            Some(top) => top,
            None => parsed(b"{\"tlasm\": 1}", &path)?,
        };
        let mut w = Workspace::load(&self.root, top)?;
        let Some(cur) = w.member_at(&self.here) else {
            return Err(Error::Unlisted { path });
        };
        members(&mut w.members[cur].manifest, "dependencies", true, &path)?;
        members(&mut w.members[cur].manifest, "devDependencies", dev, &path)?;
        Ok((w, cur))
    }

    /// No name may be in both tables.
    fn one_table(&self, manifest: &Json) -> Result<()> {
        let both = |k: &[u8]| manifest.get(b"dependencies").and_then(|d| d.get(k)).is_some();
        if let Some(Json::Object(dev)) = manifest.get(b"devDependencies") {
            if let Some((name, _)) = dev.iter().find(|(k, _)| both(k)) {
                return Err(Error::InBoth { path: self.manifest_path(), name: String::from_utf8_lossy(name).into_owned() });
            }
        }
        Ok(())
    }

    /// The packages the manifests' dependencies take now, whatever the lock
    /// says. Writes nothing.
    pub fn resolve(&self) -> Result<Vec<Locked>> {
        let (w, cur) = self.load(false)?;
        self.one_table(&w.members[cur].manifest)?;
        let mut repos = Repos::default();
        let mut ps = resolve(&mut repos, &w)?;
        for p in &mut ps {
            p.read_blobs(&mut repos)?;
            p.hash = p.digest(&p.text);
        }
        let locked = |p: Package| {
            let source = match p.path {
                Some(path) => Source::Member { path, version: p.version },
                None => Source::Git { git: p.git, commit: p.commit, tag: p.tag },
            };
            Locked { name: p.name, source, files: p.files, hash: p.hash }
        };
        Ok(ps.into_iter().map(locked).collect())
    }

    fn run(&self, installing: bool, mode: Mode, tell: &mut Tell<'_>) -> Result<()> {
        let (w, cur) = self.load(false)?;
        self.one_table(&w.members[cur].manifest)?;
        update(&mut Repos::default(), &w, None, installing, mode, tell)
    }

    /// `-lock`: writes tlasm.lock, installs nothing.
    pub fn lock(&self, locked: bool, tell: &mut Tell<'_>) -> Result<()> {
        self.run(false, if locked { Mode::Locked } else { Mode::Update }, tell)
    }

    /// `-sync`: locks, then makes tlasm_modules match the lock.
    pub fn sync(&self, mode: Mode, tell: &mut Tell<'_>) -> Result<()> {
        self.run(true, mode, tell)
    }

    /// `-add [-dev] URL[@TAG]` or a member's `DIR`: writes the dependency,
    /// locks and syncs.
    pub fn add(&self, given: &str, dev: bool, tell: &mut Tell<'_>) -> Result<()> {
        let path = self.manifest_path();
        let (mut w, cur) = self.load(dev)?;
        let mut repos = Repos::default();
        let key = if dev { "devDependencies" } else { "dependencies" };
        // a directory, written as one, is a member to take by path
        let directory = given.starts_with('/') || given == "." || given == ".." || given.starts_with("./") || given.starts_with("../");
        let (name, mut d) = if directory {
            w.new_path_dependency(cur, given)?
        } else {
            // an @ past the URL's host starts the tag
            let past = match given.find("://") {
                Some(i) => given[i + 3..].find('/').map(|j| i + 3 + j),
                None => given.find(':'),
            };
            let (url, tag) = match past.and_then(|p| given[p..].find('@').map(|j| p + j)) {
                Some(i) => (&given[..i], Some(&given[i + 1..])),
                None => (given, None),
            };
            new_dependency(&mut repos, url, tag)?
        };
        let manifest = &mut w.members[cur].manifest;
        if let Some(files) = manifest.get(key.as_bytes()).and_then(|t| t.get(name.as_bytes())).and_then(|d| d.get(b"modules")) {
            d.push((b"modules".to_vec(), files.clone()));
        }
        if directory && !version_two(manifest) {
            manifest.set(b"tlasm", Json::Number(b"2".to_vec()));
        }
        if let Some(table) = members(manifest, key, true, &path)? {
            match table.iter_mut().find(|(k, _)| k == name.as_bytes()) {
                Some((_, had)) => *had = Json::Object(d),
                None => table.push((name.into_bytes(), Json::Object(d))),
            }
        }
        self.one_table(manifest)?;
        update(&mut repos, &w, Some((&path, &w.members[cur].manifest)), true, Mode::Update, tell)
    }

    /// `-remove NAME`: deletes the dependency, locks and syncs.
    pub fn remove(&self, name: &str, tell: &mut Tell<'_>) -> Result<()> {
        let path = self.manifest_path();
        let (mut w, cur) = self.load(false)?;
        let manifest = &mut w.members[cur].manifest;
        let mut removed = false;
        for key in ["dependencies", "devDependencies"] {
            let Some(table) = members(manifest, key, false, &path)? else {
                continue;
            };
            if let Some(k) = table.iter().position(|(k, _)| k == name.as_bytes()) {
                table.remove(k);
                removed = true;
                break;
            }
        }
        if !removed {
            return Err(Error::NoDependency { path, name: name.to_owned() });
        }
        self.one_table(manifest)?;
        update(&mut Repos::default(), &w, Some((&path, &w.members[cur].manifest)), true, Mode::Update, tell)
    }
}
