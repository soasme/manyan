//! The TLA+ spec manager, `manyan -add`, `-remove`, `-lock` and `-sync`
//! (docs/tlasm.md), with no `git`: manyan.c's `tl_*`, function by function,
//! with its messages. A repository is `file://` or `https://`; SSH sources are
//! the C program's alone. `-test` is its too.
//!
//! [`command`] is the whole command line, as `manyan` runs it in the current
//! directory:
//!
//! ```no_run
//! std::process::exit(manyan::tlasm::command(["-sync", "-locked"]).into());
//! ```

mod git;

use std::cmp::Ordering;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::backend::{Error, Json, file_name, package_path, package_url, parse_manifest, root, string, write_json};
use git::Repo;

const USAGE: &str = "usage: manyan -add [-dev] URL[@TAG] | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test";
const ERROR: u8 = 255;

type Result<T> = std::result::Result<T, Error>;
/// A JSON object's members, in its order.
type Members = Vec<(Vec<u8>, Json)>;

fn die<T>(message: impl std::fmt::Display) -> Result<T> {
    Err(Error(format!("tlasm: {message}")))
}

fn out(line: impl std::fmt::Display) {
    let _ = writeln!(io::stdout(), "{line}");
}

/// What the system says of an error, as strerror does.
fn why(e: &io::Error) -> String {
    let text = e.to_string();
    text.split(" (os error").next().unwrap_or(&text).to_owned()
}

/// The text of the manifest or lock at path, None if there is none: one that
/// cannot be read is an error, never taken for none.
fn read_manifest(path: &str) -> Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => die(format_args!("{path}: cannot read it: {}", why(&e))),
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
                if !url.starts_with("file://") && !url.starts_with("https://") {
                    let source = source(url);
                    let (host, path) = source.split_once('/').unwrap_or((&source, ""));
                    // a port of ssh's is not one of https's
                    let host = host.rsplit_once(':').filter(|(_, p)| p.bytes().all(|c| c.is_ascii_digit())).map_or(host, |(h, _)| h);
                    return die(format_args!(
                        "{url}: this package does not do SSH: write it https://{host}/{path}, or use the manyan program"
                    ));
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
            return die(format_args!("cannot read {url}"));
        };
        Ok(refs
            .iter()
            .filter_map(|r| Some((r.name.strip_prefix("refs/tags/")?.to_owned(), r.peeled.as_ref().unwrap_or(&r.id).clone())))
            .collect())
    }

    fn fetch(&mut self, url: &str, commit: &str) -> Result<&mut Repo> {
        let repo = self.get(url)?;
        if !repo.fetch(commit) {
            return die(format_args!("{url} has no commit {commit}"));
        }
        Ok(repo)
    }

    /// The regular file at path of commit, or None if there is none.
    fn blob(&mut self, url: &str, commit: &str, path: &str) -> Result<Option<Vec<u8>>> {
        let repo = self.fetch(url, commit)?;
        let cannot = || die(format_args!("cannot read {path} of {url}"));
        let Ok(found) = repo.find(commit, path) else {
            return cannot();
        };
        let Some((mode, object)) = found else {
            return Ok(None);
        };
        if Repo::kind(mode) != Repo::FILE_MODE {
            return die(format_args!("{path} of {url} is not a regular file"));
        }
        match repo.blob(&object) {
            Some(data) => Ok(Some(data)),
            None => cannot(),
        }
    }

    /// The manifest at commit, or None.
    fn manifest(&mut self, url: &str, commit: &str) -> Result<Option<Json>> {
        let text = self.blob(url, commit, "tlasm.json")?;
        text.map(|t| parse_manifest(&t, &format!("tlasm.json of {url}"))).transpose()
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
        let not_a_range = || die(format_args!("not a version range: \"{range}\""));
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
        return die(format_args!("a version range needs a lower bound, ^, >= or a version: \"{range}\""));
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
    Version,
    Tag,
    Commit,
}

impl How {
    fn word(self) -> &'static str {
        match self {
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
}

/// The requirement of dependency name, checked.
fn dependency(name: &str, d: &Json, by: &str, local: bool) -> Result<Req> {
    let chars = |c: u8| c.is_ascii_alphanumeric() || b"_.-".contains(&c);
    if !name.starts_with(|c: char| c.is_ascii_alphanumeric()) || !name.bytes().all(chars) {
        return die(format_args!("{by} requires a package of a bad name: {name}"));
    }
    let given: Vec<How> = [How::Version, How::Tag, How::Commit].into_iter().filter(|h| d.get(h.word().as_bytes()).is_some()).collect();
    let spec = given.first().and_then(|h| d.str(h.word()));
    let (Some(git), [how], Some(spec)) = (d.str("git"), &given[..], spec) else {
        return die(format_args!("{by}: {name} takes \"git\" and one of \"version\", \"tag\" and \"commit\""));
    };
    if !url_taken(&git, local) {
        return die(format_args!("{by}: {name}: not an https://, ssh:// or user@host:path URL: {git}"));
    }
    if *how == How::Tag && (spec.is_empty() || dashed(&spec) || spec.contains([' ', '\t', '\n', ':'])) {
        return die(format_args!("{by}: {name}: not a tag: {spec}"));
    }
    if *how == How::Commit && !is_commit(&spec) {
        return die(format_args!("{by}: {name}: not a commit's full name: {spec}"));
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
    })
}

/// The requirements of manifest's table of this key.
fn require(q: &mut Vec<Req>, manifest: &Json, key: &str, by: &str, local: bool) -> Result<()> {
    match manifest.get(key.as_bytes()) {
        None => {}
        Some(Json::Object(deps)) => {
            for (name, d) in deps {
                q.push(dependency(&String::from_utf8_lossy(name), d, by, local)?);
            }
        }
        Some(_) => return die(format_args!("{by}: \"{key}\" is not an object")),
    }
    Ok(())
}

/// q's commit: a range's lowest version tag, a tag's or itself.
fn take(repos: &mut Repos, q: &mut Req) -> Result<()> {
    repos.get(&q.git)?;
    match q.how {
        How::Commit => q.commit.clone_from(&q.spec),
        How::Tag => {
            let Some((_, commit)) = repos.tags(&q.git)?.into_iter().find(|(t, _)| *t == q.spec) else {
                return die(format_args!("{}: no tag {} in {}", q.name, q.spec, q.git));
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
                return die(format_args!("{}: no version tag of {} satisfies {}", q.name, q.git, q.spec));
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
}

fn conflict<T>(q: &[Req], name: &str) -> Result<T> {
    let mut message = format!("conflicting requirements for {name}:");
    for r in q.iter().filter(|r| r.name == name) {
        message.push_str(&format!("\n  {} requires {} {} of {}", r.by, r.how.word(), r.spec, r.git));
    }
    die(message)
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
            return die(format_args!("{}: not a file's path: {path}", self.name));
        }
        self.files.push(path.to_owned());
        Ok(())
    }

    /// The files it gives: the dependency's "modules", its manifest's, or
    /// those of its modules/ directory or else its root.
    fn list(&mut self, repos: &mut Repos, given: Option<&Json>) -> Result<()> {
        let manifest = repos.manifest(&self.git, &self.commit)?;
        let files = manifest.as_ref().and_then(|m| m.get(b"files"));
        let text = |j: &Json| match j {
            Json::String(s) => String::from_utf8_lossy(s).into_owned(),
            _ => String::new(),
        };
        if let Some(given) = given.or_else(|| manifest.as_ref().and_then(|m| m.get(b"modules"))) {
            if let Json::Array(given) = given {
                for path in given.iter().map(text) {
                    if !module_path(&path) {
                        return die(format_args!("{}: not a module's path: {path}", self.name));
                    }
                    self.add_file(&path)?;
                }
            }
        } else {
            let repo = repos.fetch(&self.git, &self.commit)?;
            let (dir, names) = match repo.files(&self.commit, Some("modules")) {
                Some(names) => ("modules/", names),
                None => match repo.files(&self.commit, None) {
                    Some(names) => ("", names),
                    None => return die(format_args!("cannot list {}", self.git)),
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
            return die(format_args!(
                "{}: {} gives no module: no \"modules\", and no .tla file in modules/ or its root",
                self.name, self.git
            ));
        }
        // a package's other files come with it, whatever modules are taken
        if let Some(files) = files {
            let listed: &[Json] = match files {
                Json::Array(a) => a,
                // and a string or an object that is not empty, as manyan.c counts it
                Json::Object(o) if !o.is_empty() => return die(format_args!("{}: \"files\" lists what is not a module's: ", self.name)),
                Json::String(t) if !t.is_empty() => return die(format_args!("{}: \"files\" lists what is not a module's: ", self.name)),
                _ => &[],
            };
            for path in listed.iter().map(text) {
                if !package_path(path.as_bytes()) || ends(&path, ".tla") {
                    return die(format_args!("{}: \"files\" lists what is not a module's: {path}", self.name));
                }
                self.add_file(&path)?;
            }
        }
        self.files.sort_by(|a, b| name_of(a).cmp(name_of(b)));
        Ok(())
    }

    fn read_blobs(&mut self, repos: &mut Repos) -> Result<()> {
        repos.get(&self.git)?;
        self.text.clear();
        for f in &self.files {
            let Some(data) = repos.blob(&self.git, &self.commit, f)? else {
                return die(format_args!("{}: {f} is not in {} at {}", self.name, self.git, self.commit));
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
fn resolve(repos: &mut Repos, manifest: &Json) -> Result<Vec<Package>> {
    let mut q = Vec::new();
    require(&mut q, manifest, "dependencies", "the project", true)?;
    require(&mut q, manifest, "devDependencies", "the project", true)?; // the root's alone
    let nroot = q.len();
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
        if q[..i - 1].iter().any(|k| k.name == a.name && k.commit == a.commit) {
            continue;
        }
        let Some(m) = repos.manifest(&a.git, &a.commit)? else {
            continue;
        };
        if let Some(name) = m.str("name").filter(|n| *n != a.name) {
            return die(format_args!("{} requires {} of {}, whose tlasm.json names it {name}", a.by, a.name, a.git));
        }
        let by = match &a.tag {
            Some(tag) => format!("{} {tag:.64}", a.name),
            None => format!("{} {:.12}", a.name, a.commit),
        };
        let local = a.git.starts_with("file://");
        require(&mut q, &m, "dependencies", &by, local)?;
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
        p.list(repos, files)?;
        ps.push(p);
    }
    Ok(ps)
}

/* ------------------------------------------------------ lock and directory */

/// tlasm.lock's packages.
fn locked(lock: Option<&Json>) -> Result<Vec<Package>> {
    let Some(Json::Object(all)) = lock.and_then(|l| l.get(b"packages")) else {
        return Ok(Vec::new());
    };
    let mut ps = Vec::new();
    for (name, j) in all {
        let name = String::from_utf8_lossy(name).into_owned();
        let bad = || die(format_args!("tlasm.lock: a bad entry for {name}"));
        let (Some(git), Some(commit), Some(hash), Some(Json::Array(files))) =
            (j.str("git"), j.str("commit"), j.str("hash"), j.get(b"files"))
        else {
            return bad();
        };
        let hexed = commit.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
        if !url_taken(&git, true) || commit.len() < 40 || !hexed || hash.len() != 71 {
            return bad();
        }
        let mut p = Package { name, git, commit, tag: j.str("tag"), hash, ..Package::default() };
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

/// Whether tlasm_modules holds ps's files, each package's of its hash, and no
/// other .tla file.
fn installed(dir: &str, ps: &[Package]) -> bool {
    modules_of(dir).iter().all(|f| listed(ps, f))
        && ps.iter().all(|p| {
            let text: std::result::Result<Vec<_>, _> = p.files.iter().map(|f| fs::read(at(dir, name_of(f).as_bytes()))).collect();
            text.is_ok_and(|t| p.digest(&t) == p.hash)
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
        return die(format_args!("cannot write {path}"));
    }
    Ok(())
}

/// Makes dir's .tla files those of ps. A file the lock already pinned that had
/// other contents, or one of no package, is told. All the new files are
/// written before one replaces an old.
fn install(dir: &str, ps: &[Package], old: &[Package], current: bool) -> Result<()> {
    match fs::create_dir(dir) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return die(format_args!("cannot make {dir}")),
        _ => {}
    }
    for file in modules_of(dir) {
        let path = at(dir, &file);
        if !fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir()) {
            continue;
        }
        let shown = shown(dir, &file);
        if listed(ps, &file) {
            return die(format_args!("cannot write {shown}: it is a directory"));
        }
        if let Err(e) = fs::remove_dir(&path) {
            return die(format_args!("cannot remove {shown}: {}", why(&e))); // an empty one goes
        }
        if !listed(old, &file) {
            out(format_args!("tlasm: removed {shown}, which is not in tlasm.lock"));
        }
    }
    let mut new: Vec<String> = Vec::new();
    for p in ps {
        for (f, text) in p.files.iter().zip(&p.text) {
            let path = format!("{dir}/{}", name_of(f));
            let had = fs::read(&path).ok();
            if had.as_ref() == Some(text) {
                continue;
            }
            if current && had.is_some() {
                out(format_args!("tlasm: restored {path}, which did not match tlasm.lock"));
            }
            if !stage(&path, text) {
                for done in &new {
                    let _ = fs::remove_file(staged(done));
                }
                return die(format_args!("cannot write {path}"));
            }
            new.push(path);
        }
    }
    for path in &new {
        if fs::rename(staged(path), path).is_err() {
            return die(format_args!("cannot write {path}"));
        }
    }
    // other files are removed only as the old lock listed them
    for f in old.iter().flat_map(|p| &p.files) {
        let file = name_of(f);
        if ends(file, ".tla") || listed(ps, file.as_bytes()) {
            continue;
        }
        match fs::remove_file(format!("{dir}/{file}")) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => return die(format_args!("cannot remove {dir}/{file}: {}", why(&e))),
            _ => {}
        }
    }
    for file in modules_of(dir) {
        if listed(ps, &file) {
            continue;
        }
        let shown = shown(dir, &file);
        if let Err(e) = fs::remove_file(at(dir, &file)) {
            return die(format_args!("cannot remove {shown}: {}", why(&e)));
        }
        if current || !listed(old, &file) {
            out(format_args!("tlasm: removed {shown}, which is not in tlasm.lock"));
        }
    }
    Ok(())
}

/// A line of what a new lock adds or drops.
fn change(sign: char, p: &Package, other: &[Package]) {
    if other.iter().any(|o| o.name == p.name && o.commit == p.commit) {
        return;
    }
    match &p.tag {
        Some(tag) => out(format_args!(" {sign} {} {tag:.64}", p.name)),
        None => out(format_args!(" {sign} {} {:.12}", p.name, p.commit)),
    }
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

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

/// docs/tlasm.md, Commands: writes the lock if it is not of the manifest's
/// dependencies (never if frozen, an error if locked), then, to install, makes
/// tlasm_modules match it; and the manifest, if edited.
fn sync(repos: &mut Repos, r: &str, manifest: &Json, edited: bool, installing: bool, only_locked: bool, frozen: bool) -> Result<()> {
    let (lock_path, dir) = (format!("{r}tlasm.lock"), format!("{r}tlasm_modules"));
    let lock = read_manifest(&lock_path)?.map(|t| parse_manifest(&t, &lock_path)).transpose()?;
    let (deps, dev) = (table(manifest, "dependencies"), table(manifest, "devDependencies"));
    let old = locked(lock.as_ref())?;
    let current = lock
        .as_ref()
        .is_some_and(|l| frozen || (same(l.get(b"requires"), Some(&deps)) && same(Some(&table(l, "devRequires")), Some(&dev))));
    if frozen && lock.is_none() {
        return die("there is no tlasm.lock; run manyan -lock");
    }
    // a lock is committed as a manifest is: one it is installed from names a
    // file:// package only where the manifest has a file:// dependency
    let local = [&deps, &dev].iter().any(|t| match t {
        Json::Object(o) => o.iter().any(|(_, d)| d.str("git").is_some_and(|g| g.starts_with("file://"))),
        _ => false,
    });
    if current && !local {
        if let Some(p) = old.iter().find(|p| p.git.starts_with("file://")) {
            return die(format_args!("tlasm.lock: {} is a file:// package, which tlasm.json has no way to reach", p.name));
        }
    }
    if only_locked && !current {
        return die(if lock.is_some() {
            "tlasm.lock is out of date with tlasm.json; run manyan -lock"
        } else {
            "there is no tlasm.lock; run manyan -lock"
        });
    }
    let manifest_path = format!("{r}tlasm.json");
    if current && (!installing || installed(&dir, &old)) {
        if edited {
            save_json(&manifest_path, manifest)?;
        }
        if installing {
            out(format_args!("tlasm: {} package{} up to date", old.len(), plural(old.len())));
        } else {
            out("tlasm: tlasm.lock is up to date");
        }
        return Ok(());
    }
    let mut ps = if current { old.clone() } else { resolve(repos, manifest)? };
    for i in 0..ps.len() {
        let (before, rest) = ps.split_at_mut(i);
        let p = &mut rest[0];
        if let (false, Some(tag)) = (current, &p.tag) {
            let moved = |o: &&Package| o.tag.as_ref() == Some(tag) && source(&p.git) == source(&o.git) && p.commit != o.commit;
            if let Some(o) = old.iter().find(moved) {
                return die(format_args!(
                    "{}: tag {tag} of {} moved from {} to {}; to take it, delete tlasm.lock and run manyan -sync",
                    p.name, p.git, o.commit, p.commit
                ));
            }
        }
        p.read_blobs(repos)?;
        let hash = p.digest(&p.text);
        if current && hash != p.hash {
            return die(format_args!(
                "{}: the files of {} at {} do not have tlasm.lock's hash {}, but {hash}",
                p.name, p.git, p.commit, p.hash
            ));
        }
        p.hash = hash;
        // one file name each, on a file system that ignores case too
        for other in before.iter() {
            for f in &p.files {
                let file = name_of(f);
                if other.files.iter().any(|g| name_of(g).eq_ignore_ascii_case(file)) {
                    return die(format_args!("{} and {} both give module file {file}", other.name, p.name));
                }
            }
        }
        for (a, f) in p.files.iter().enumerate() {
            let file = name_of(f);
            if p.files[..a].iter().any(|g| name_of(g).eq_ignore_ascii_case(file)) {
                return die(format_args!("{} gives {file} twice", p.name));
            }
        }
    }
    if installing {
        install(&dir, &ps, &old, current)?;
    }
    if !current {
        let mut packages = Vec::new();
        for p in &ps {
            let mut j = vec![(b"git".to_vec(), string(&p.git)), (b"commit".to_vec(), string(&p.commit))];
            j.extend(p.tag.as_ref().map(|t| (b"tag".to_vec(), string(t))));
            j.push((b"files".to_vec(), Json::Array(p.files.iter().map(|f| string(f)).collect())));
            j.push((b"hash".to_vec(), string(&p.hash)));
            packages.push((p.name.clone().into_bytes(), Json::Object(j)));
        }
        let mut new = vec![(b"tlasm".to_vec(), Json::Number(b"1".to_vec())), (b"requires".to_vec(), deps)];
        if size(&dev) > 0 {
            new.push((b"devRequires".to_vec(), dev));
        }
        new.push((b"packages".to_vec(), Json::Object(packages)));
        save_json(&lock_path, &Json::Object(new))?;
    }
    if edited {
        save_json(&manifest_path, manifest)?;
    }
    out(format_args!("tlasm: {} {} package{}", if installing { "installed" } else { "locked" }, ps.len(), plural(ps.len())));
    if !current {
        for p in &old {
            change('-', p, &ps);
        }
    }
    // what the lock gains, or all of a current one's, as it is installed
    for p in &ps {
        change('+', p, if current { &[] } else { &old });
    }
    Ok(())
}

/* ---------------------------------------------------------------- commands */

/// The dependency -add writes for url, at tag if given: a version tag's range,
/// another tag, or a commit; and its name, the package's own or the URL's last
/// part.
fn new_dependency(repos: &mut Repos, url: &str, tag: Option<&str>) -> Result<(String, Members)> {
    if !url_taken(url, true) {
        return die(format_args!("not an https://, ssh://, file:// or user@host:path URL: {url}"));
    }
    repos.get(url)?;
    let mut commit: Option<String> = None;
    let mut found: Option<String> = None;
    match tag {
        Some(t) if is_commit(t) => commit = Some(t.to_owned()),
        Some(t) => {
            let Some((_, c)) = repos.tags(url)?.into_iter().find(|(name, _)| name == t) else {
                return die(format_args!("no tag {t} in {url}"));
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
            None => return die(format_args!("cannot read {url}")),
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
        _ => die(format_args!("{path}: \"{key}\" is not an object")),
    }
}

fn dispatch(args: &[String]) -> Result<u8> {
    let verb = args.first().map_or("", String::as_str);
    let (add, removing, syncing) = (verb == "-add", verb == "-remove", verb == "-sync");
    let to_dev = add && args.len() == 3 && args[1] == "-dev";
    let flag = !add && !removing && args.len() == 2;
    let only_locked = flag && args[1] == "-locked";
    let frozen = flag && syncing && args[1] == "-frozen";
    let wanted = 1 + usize::from(add || removing) + usize::from(only_locked || frozen) + usize::from(to_dev);
    if !(add || removing || syncing || verb == "-lock") || args.len() != wanted {
        let _ = writeln!(io::stderr(), "{USAGE}");
        return Ok(ERROR);
    }
    let found = root("");
    if found.is_none() && !add {
        return die("no tlasm.json here or above");
    }
    let r = found.unwrap_or_default();
    let path = format!("{r}tlasm.json");
    let text = read_manifest(&path)?;
    let mut manifest = parse_manifest(text.as_deref().unwrap_or(b"{\"tlasm\": 1}"), &path)?;
    members(&mut manifest, "dependencies", true, &path)?;
    members(&mut manifest, "devDependencies", to_dev, &path)?;
    let mut repos = Repos::default();
    if add {
        let key = if to_dev { "devDependencies" } else { "dependencies" };
        // an @ past the URL's host starts the tag
        let given = &args[1 + usize::from(to_dev)];
        let past = match given.find("://") {
            Some(i) => given[i + 3..].find('/').map(|j| i + 3 + j),
            None => given.find(':'),
        };
        let (url, tag) = match past.and_then(|p| given[p..].find('@').map(|j| p + j)) {
            Some(i) => (&given[..i], Some(&given[i + 1..])),
            None => (&given[..], None),
        };
        let (name, mut d) = new_dependency(&mut repos, url, tag)?;
        if let Some(files) = manifest.get(key.as_bytes()).and_then(|t| t.get(name.as_bytes())).and_then(|d| d.get(b"modules")) {
            d.push((b"modules".to_vec(), files.clone()));
        }
        if let Some(table) = members(&mut manifest, key, true, &path)? {
            match table.iter_mut().find(|(k, _)| k == name.as_bytes()) {
                Some((_, had)) => *had = Json::Object(d),
                None => table.push((name.into_bytes(), Json::Object(d))),
            }
        }
    } else if removing {
        let mut removed = false;
        for key in ["dependencies", "devDependencies"] {
            let Some(table) = members(&mut manifest, key, false, &path)? else {
                continue;
            };
            if let Some(k) = table.iter().position(|(k, _)| k == args[1].as_bytes()) {
                table.remove(k);
                removed = true;
                break;
            }
        }
        if !removed {
            return die(format_args!("{path}: no dependency {}", args[1]));
        }
    }
    let both = |k: &[u8]| manifest.get(b"dependencies").and_then(|d| d.get(k)).is_some();
    if let Some(Json::Object(dev)) = manifest.get(b"devDependencies") {
        if let Some((name, _)) = dev.iter().find(|(k, _)| both(k)) {
            let name = String::from_utf8_lossy(name);
            return die(format_args!("{path}: {name} is in both \"dependencies\" and \"devDependencies\""));
        }
    }
    sync(&mut repos, &r, &manifest, add || removing, verb != "-lock", only_locked, frozen)?;
    Ok(0)
}

/// Runs a tlasm command line, `-add`, `-remove`, `-lock` or `-sync` and what
/// follows it, in the current directory, and gives the exit status `manyan`
/// would, with its output.
pub fn command<I: IntoIterator<Item = S>, S: AsRef<str>>(args: I) -> u8 {
    let args: Vec<String> = args.into_iter().map(|a| a.as_ref().to_owned()).collect();
    dispatch(&args).unwrap_or_else(|e| {
        let _ = writeln!(io::stderr(), "{e}");
        ERROR
    })
}
