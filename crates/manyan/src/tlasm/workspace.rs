//! A project's manifest and, of a workspace, its members' (docs/tlasm.md,
//! Workspaces): manyan.c's `tl_workspace` and what asks it.

use std::fs;

use super::{
    Error, How, Package, Repos, Req, Result, chars_of_a_name, in_range, name_of, parsed, read_manifest, same, size, table, version,
};
use crate::backend::{Json, expand, matches, package_path, real, string};

/// The members of a JSON object, in order.
type Object = Vec<(Vec<u8>, Json)>;

pub(super) struct Member {
    /// Its directory from the root, "" the root's own.
    pub rel: String,
    pub manifest: Json,
}

pub(super) struct Workspace {
    pub root: String,
    /// Whether the root's manifest has a "workspace".
    pub workspace: bool,
    /// The root first, then the members in the byte order of their directories.
    pub members: Vec<Member>,
}

/// The manifest of the directory dir, or None.
pub(super) fn peek(dir: &str) -> Result<Option<Json>> {
    let path = format!("{dir}tlasm.json");
    read_manifest(&path)?.map(|text| parsed(&text, &path)).transpose()
}

pub(super) fn version_two(manifest: &Json) -> bool {
    matches!(manifest.get(b"tlasm"), Some(Json::Number(n)) if std::str::from_utf8(n).ok().and_then(|n| n.parse::<f64>().ok()) == Some(2.0))
}

/// A manifest with a path dependency says "tlasm": 2, checked as it is read: a
/// lock that is current resolves nothing.
fn path_version(manifest: &Json, rel: &str) -> Result<()> {
    for key in [&b"dependencies"[..], b"devDependencies"] {
        if let Some(Json::Object(t)) = manifest.get(key) {
            if t.iter().any(|(_, d)| d.get(b"path").is_some()) && !version_two(manifest) {
                let slash = if rel.is_empty() { "" } else { "/" };
                return Err(Error::PathNeedsTwo { manifest: format!("{rel}{slash}tlasm.json") });
            }
        }
    }
    Ok(())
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
        path_version(&manifest, "")?;
        let ws = manifest.get(b"workspace").cloned();
        let mut w = Workspace { root: root.to_owned(), workspace: ws.is_some(), members: Vec::new() };
        let two = version_two(&manifest);
        w.members.push(Member { rel: String::new(), manifest });
        let Some(ws) = ws else {
            return Ok(w);
        };
        if !two {
            return Err(Error::WorkspaceNeedsTwo);
        }
        let exclude = ws.get(b"exclude");
        let Some(Json::Array(listed)) = ws.get(b"members") else {
            return Err(Error::BadWorkspace);
        };
        let excluded: &[Json] = match exclude {
            None => &[],
            Some(Json::Array(a)) => a,
            Some(_) => return Err(Error::BadWorkspace),
        };
        for p in listed.iter().chain(excluded) {
            if !matches!(p, Json::String(p) if package_path(p)) {
                return Err(Error::NotUnderRoot);
            }
        }
        for p in listed {
            let Json::String(pattern) = p else { continue };
            let pattern = String::from_utf8_lossy(pattern);
            let mut dirs = Vec::new();
            expand(root, "", &pattern, &mut dirs);
            for rel in dirs {
                if matches(exclude, rel.as_bytes()) || w.members.iter().any(|m| m.rel == rel) {
                    continue;
                }
                let dir = w.dir(&rel);
                let Some(manifest) = peek(&dir)? else {
                    if pattern.contains('*') {
                        continue;
                    }
                    return Err(Error::NoMemberManifest { dir: rel });
                };
                if manifest.get(b"workspace").is_some() {
                    return Err(Error::NestedWorkspace { dir: rel });
                }
                if fs::symlink_metadata(format!("{dir}tlasm.lock")).is_ok() {
                    return Err(Error::MemberLock { dir: rel });
                }
                path_version(&manifest, &rel)?;
                w.members.push(Member { rel, manifest });
            }
        }
        w.members[1..].sort_by(|a, b| a.rel.cmp(&b.rel));
        for i in 0..w.members.len() {
            for k in 0..i {
                let (a, b) = (w.members[k].manifest.str("name"), w.members[i].manifest.str("name"));
                if let Some(name) = a.filter(|a| Some(a) == b.as_ref()) {
                    let first = if w.members[k].rel.is_empty() { "the root".to_owned() } else { w.members[k].rel.clone() };
                    return Err(Error::SameName { first, second: w.members[i].rel.clone(), name });
                }
            }
        }
        Ok(w)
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

    /// A lock's "members": what each member requires, of those that require.
    pub fn member_requires(&self) -> Json {
        let mut all = Vec::new();
        for m in &self.members[1..] {
            let mut e = Vec::new();
            for (key, as_key) in [("dependencies", &b"requires"[..]), ("devDependencies", b"devRequires")] {
                if let Some(t) = m.manifest.get(key.as_bytes()).filter(|t| size(t) > 0) {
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
