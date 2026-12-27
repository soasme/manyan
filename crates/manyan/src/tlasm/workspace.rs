//! A project's manifest and, of a workspace, its members' (docs/tlasm.md,
//! Workspaces): manyan.c's `tl_workspace` and what asks it.

use super::{Error, How, Package, Repos, Req, Result, chars_of_a_name, in_range, name_of, same, size, table, version};
use crate::backend::{self, Json, Member, real, string};

/// The members of a JSON object, in order.
type Object = Vec<(Vec<u8>, Json)>;

pub(super) struct Workspace {
    pub root: String,
    /// Whether the root's manifest has a "workspace".
    pub workspace: bool,
    /// The root first, then the members in the byte order of their directories.
    pub members: Vec<Member>,
}

/// The manifest of the directory dir, or None.
pub(super) fn peek(dir: &str) -> Result<Option<Json>> {
    backend::peek(dir).map_err(|e| Error::Manifest(e.to_string()))
}

/// The path from the directory from to to, both from the workspace's root.
fn relative(from: &str, to: &str) -> String {
    let (a, b) = (from.as_bytes(), to.as_bytes());
    let mut common = 0;
    for i in 0.. {
        let ended = |s: &[u8]| s.get(i).is_none_or(|&c| c == b'/');
        if ended(a) && ended(b) {
            common = i;
        }
        if i >= a.len() || a.get(i) != b.get(i) {
            break;
        }
    }
    let mut path: String = from[common..].split('/').filter(|p| !p.is_empty()).map(|_| "../").collect();
    let rest = &to[common..];
    path.push_str(rest.strip_prefix('/').unwrap_or(rest));
    if path.ends_with('/') {
        path.pop();
    }
    if path.is_empty() { ".".to_owned() } else { path }
}

impl Workspace {
    /// The project at root, its manifest given, and its workspace's members.
    pub fn load(root: &str, manifest: Json) -> Result<Workspace> {
        let members = backend::members(root, manifest).map_err(|e| Error::Manifest(e.to_string()))?;
        let workspace = members[0].manifest.get(b"workspace").is_some();
        Ok(Workspace { root: root.to_owned(), workspace, members })
    }

    /// The directory of member rel, as a prefix of a path.
    pub fn dir(&self, rel: &str) -> String {
        if rel.is_empty() { self.root.clone() } else { format!("{}{rel}/", self.root) }
    }

    /// The member at the directory path.
    pub fn member_at(&self, path: &str) -> Option<usize> {
        let at = real(path)?;
        self.members.iter().position(|m| real(&self.dir(&m.rel)).as_ref() == Some(&at))
    }

    /// Every member's tables of dependencies and devDependencies.
    pub fn tables(&self) -> impl Iterator<Item = &Json> {
        self.members.iter().flat_map(|m| [&b"dependencies"[..], b"devDependencies"].into_iter().filter_map(|k| m.manifest.get(k)))
    }

    /// The requirement of {"path": ...}, of the member from (None: a package's).
    pub fn path_dependency(&self, from: Option<usize>, name: &str, d: &Json, by: &str) -> Result<Req> {
        let (by, name) = (by.to_owned(), name.to_owned());
        if !chars_of_a_name(&name) {
            return Err(Error::BadName { by, name });
        }
        let Some(from) = from else {
            return Err(Error::PathInPackage { by, name });
        };
        let other = [&b"git"[..], b"tag", b"commit"].iter().any(|k| d.get(k).is_some());
        let Some(path) = d.str("path").filter(|_| !other) else {
            return Err(Error::BadPathDependency { by, name });
        };
        if !self.workspace {
            return Err(Error::PathNeedsWorkspace { by, name });
        }
        let Some(i) = self.member_at(&format!("{}{path}", self.dir(&self.members[from].rel))) else {
            return Err(Error::NotAMember { by, name, path });
        };
        if i == from {
            return Err(Error::OwnPackage { by, name });
        }
        let m = &self.members[i];
        let rel = if m.rel.is_empty() { ".".to_owned() } else { m.rel.clone() };
        let is = m.manifest.str("name");
        if let Some(named) = is.clone().filter(|is| *is != name) {
            return Err(Error::OtherName { by, name, url: rel, named });
        }
        if i == 0 && is.is_none() {
            return Err(Error::RootNeedsName { by, name });
        }
        if let Some(range) = d.get(b"version") {
            let Json::String(range) = range else {
                return Err(Error::VersionNotString { by, name });
            };
            let range = String::from_utf8_lossy(range).into_owned();
            let is = m.manifest.str("version");
            let holds = match is.as_deref().and_then(version) {
                Some(v) => in_range(&range, v)?,
                None => false,
            };
            if !holds {
                return Err(Error::MemberVersion { by, name, range, is });
            }
        }
        let source = format!("path:{rel}");
        Ok(Req {
            name,
            git: source.clone(),
            how: How::Path,
            spec: rel,
            by,
            files: d.get(b"modules").cloned(),
            commit: source,
            tag: None,
            version: [0; 3],
            member: Some(i),
        })
    }

    /// The dependency -add writes, from the member cur, for the member at the
    /// directory dir; and its name.
    pub fn new_path_dependency(&self, cur: usize, dir: &str) -> Result<(String, Object)> {
        let dir_ = || dir.to_owned();
        if !self.workspace {
            return Err(Error::DirNeedsWorkspace { dir: dir_() });
        }
        let Some(i) = self.member_at(dir) else {
            return Err(Error::DirNotMember { dir: dir_() });
        };
        let m = &self.members[i];
        let name = m.manifest.str("name").or_else(|| (!m.rel.is_empty()).then(|| name_of(&m.rel).to_owned()));
        let Some(name) = name else {
            return Err(Error::DirNeedsName { dir: dir_() });
        };
        let mut d = vec![(b"path".to_vec(), string(&relative(&self.members[cur].rel, &m.rel)))];
        if let Some(v) = m.manifest.str("version").filter(|v| version(v).is_some()) {
            let digits = v.strip_prefix('v').unwrap_or(&v);
            let op = if digits.matches('.').count() >= 2 { "^" } else { ">=" };
            d.push((b"version".to_vec(), string(&format!("{op}{digits}"))));
        }
        Ok((name, d))
    }

    /// A lock's "members": what each member requires, of those that require. A
    /// string counts by its length, as in manyan.c, so it is resolved, and refused.
    pub fn member_requires(&self) -> Json {
        let mut all = Vec::new();
        for m in &self.members[1..] {
            let mut e = Vec::new();
            for (key, as_key) in [("dependencies", &b"requires"[..]), ("devDependencies", b"devRequires")] {
                if let Some(t) = m.manifest.get(key.as_bytes()).filter(|t| size(t) > 0 || matches!(t, Json::String(s) if !s.is_empty())) {
                    e.push((as_key.to_vec(), t.clone()));
                }
            }
            if !e.is_empty() {
                all.push((m.rel.clone().into_bytes(), Json::Object(e)));
            }
        }
        Json::Object(all)
    }

    /// Whether lock is of the manifests' dependencies and devDependencies.
    pub fn locked_as(&self, lock: &Json) -> bool {
        let root = &self.members[0].manifest;
        let number = if self.workspace { 2.0 } else { 1.0 };
        let numbered = matches!(lock.get(b"tlasm"), Some(Json::Number(n)) if std::str::from_utf8(n).ok().and_then(|n| n.parse::<f64>().ok()) == Some(number));
        numbered
            && same(lock.get(b"requires"), Some(&table(root, "dependencies")))
            && same(Some(&table(lock, "devRequires")), Some(&table(root, "devDependencies")))
            && same(Some(&table(lock, "members")), Some(&self.member_requires()))
    }

    /// The "modules" the first requirement of name that has one gives.
    fn given(&self, name: &str) -> Option<&Json> {
        self.tables().find_map(|t| t.get(name.as_bytes())?.get(b"modules"))
    }

    /// Whether the lock's members are as their directories now are.
    pub fn paths_current(&self, repos: &mut Repos, ps: &[Package]) -> Result<bool> {
        for p in ps {
            let Some(path) = &p.path else { continue };
            let at = |m: &&Member| if m.rel.is_empty() { path == "." } else { m.rel == *path };
            let Some(m) = self.members.iter().find(at) else {
                return Ok(false);
            };
            if m.manifest.str("name").is_some_and(|n| n != p.name) || m.manifest.str("version") != p.version {
                return Ok(false);
            }
            let mut q = Package {
                name: p.name.clone(),
                git: p.git.clone(),
                commit: p.commit.clone(),
                path: p.path.clone(),
                dir: p.dir.clone(),
                ..Package::default()
            };
            q.list(repos, self.given(&p.name))?;
            if q.files != p.files {
                return Ok(false);
            }
            q.read_blobs(repos)?;
            if q.digest(&q.text) != p.hash {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
