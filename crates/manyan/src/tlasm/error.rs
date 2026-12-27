//! What tlasm says: its errors, and what a command did. `Display` gives the
//! words of docs/tlasm.md's Conformance, which every implementation shares.

use std::fmt;

/// One requirement of a name in a conflict.
#[derive(Debug, Clone)]
pub struct Requirement {
    /// "the project", or the package and the version that requires it.
    pub by: String,
    /// "version", "tag" or "commit".
    pub how: &'static str,
    pub spec: String,
    pub git: String,
}

/// Why nothing was done.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum Error {
    /// No tlasm.json at or above the directory.
    NoProject,
    /// tlasm.json, tlasm.lock or a package's manifest is not one: the line.
    Manifest(String),
    Unreadable {
        path: String,
        cause: String,
    },
    CannotMake {
        path: String,
    },
    CannotWrite {
        path: String,
    },
    CannotRemove {
        path: String,
        cause: String,
    },
    IsDirectory {
        path: String,
    },

    /// An SSH source, and no ssh to run.
    NeedsSsh {
        url: String,
        https: String,
    },
    CannotReach {
        url: String,
    },
    NoCommit {
        url: String,
        commit: String,
    },
    CannotReadFile {
        path: String,
        url: String,
    },
    NotRegular {
        path: String,
        url: String,
    },
    CannotList {
        url: String,
    },

    BadName {
        by: String,
        name: String,
    },
    BadDependency {
        by: String,
        name: String,
    },
    BadUrl {
        by: String,
        name: String,
        url: String,
    },
    BadTag {
        by: String,
        name: String,
        tag: String,
    },
    BadCommit {
        by: String,
        name: String,
        commit: String,
    },
    NotAnObject {
        of: String,
        key: String,
    },
    NotARange {
        range: String,
    },
    NoLowerBound {
        range: String,
    },
    /// A URL given to add.
    NotASource {
        url: String,
    },

    /// The repository has no such tag; `name` is the dependency's, if it is one.
    NoTag {
        name: Option<String>,
        tag: String,
        url: String,
    },
    NoVersion {
        name: String,
        url: String,
        range: String,
    },
    Conflict {
        name: String,
        requirements: Vec<Requirement>,
    },
    OtherName {
        by: String,
        name: String,
        url: String,
        named: String,
    },

    NotAModule {
        package: String,
        path: String,
    },
    NotAFile {
        package: String,
        path: String,
    },
    NotAnOtherFile {
        package: String,
        path: String,
    },
    NoModules {
        package: String,
        url: String,
    },
    MissingFile {
        package: String,
        path: String,
        url: String,
        commit: String,
    },
    SameModule {
        first: String,
        second: String,
        file: String,
    },
    ModuleTwice {
        package: String,
        file: String,
    },

    NoLock,
    OutOfDate,
    BadLockEntry {
        name: String,
    },
    /// A file:// package of the lock's that the manifest cannot reach.
    Unreachable {
        name: String,
    },
    TagMoved {
        package: String,
        tag: String,
        url: String,
        from: String,
        to: String,
    },
    Hash {
        package: String,
        url: String,
        commit: String,
        locked: String,
        found: String,
    },

    /// Of a workspace: manyan.c's words, under docs/tlasm.md, Workspaces.
    WorkspaceNeedsTwo,
    PathNeedsTwo {
        manifest: String,
    },
    BadWorkspace,
    NotUnderRoot,
    NoMemberManifest {
        dir: String,
    },
    NestedWorkspace {
        dir: String,
    },
    MemberLock {
        dir: String,
    },
    SameName {
        first: String,
        second: String,
        name: String,
    },
    PathInPackage {
        by: String,
        name: String,
    },
    BadPathDependency {
        by: String,
        name: String,
    },
    PathNeedsWorkspace {
        by: String,
        name: String,
    },
    NotAMember {
        by: String,
        name: String,
        path: String,
    },
    OwnPackage {
        by: String,
        name: String,
    },
    RootNeedsName {
        by: String,
        name: String,
    },
    VersionNotString {
        by: String,
        name: String,
    },
    MemberVersion {
        by: String,
        name: String,
        range: String,
        is: Option<String>,
    },
    NotAMemberFile {
        package: String,
        file: String,
        dir: String,
    },
    MemberHash {
        package: String,
        dir: String,
        locked: String,
        found: String,
    },
    /// `add DIR` of a directory that cannot be taken.
    DirNeedsWorkspace {
        dir: String,
    },
    DirNotMember {
        dir: String,
    },
    DirNeedsName {
        dir: String,
    },
    /// A manifest under a workspace that does not list it.
    Unlisted {
        path: String,
    },

    InBoth {
        path: String,
        name: String,
    },
    NoDependency {
        path: String,
        name: String,
    },
}

impl std::error::Error for Error {}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Error::*;
        if let Manifest(line) = self {
            return f.write_str(line);
        }
        f.write_str("tlasm: ")?;
        match self {
            Manifest(_) => Ok(()),
            NoProject => f.write_str("no tlasm.json here or above"),
            Unreadable { path, cause } => write!(f, "{path}: cannot read it: {cause}"),
            CannotMake { path } => write!(f, "cannot make {path}"),
            CannotWrite { path } => write!(f, "cannot write {path}"),
            CannotRemove { path, cause } => write!(f, "cannot remove {path}: {cause}"),
            IsDirectory { path } => write!(f, "cannot write {path}: it is a directory"),
            NeedsSsh { url, https } => write!(f, "{url}: SSH needs an ssh program on PATH, or write it {https}"),
            CannotReach { url } => write!(f, "cannot read {url}"),
            NoCommit { url, commit } => write!(f, "{url} has no commit {commit}"),
            CannotReadFile { path, url } => write!(f, "cannot read {path} of {url}"),
            NotRegular { path, url } => write!(f, "{path} of {url} is not a regular file"),
            CannotList { url } => write!(f, "cannot list {url}"),
            BadName { by, name } => write!(f, "{by} requires a package of a bad name: {name}"),
            BadDependency { by, name } => write!(f, "{by}: {name} takes \"git\" and one of \"version\", \"tag\" and \"commit\""),
            BadUrl { by, name, url } => write!(f, "{by}: {name}: not an https://, ssh:// or user@host:path URL: {url}"),
            BadTag { by, name, tag } => write!(f, "{by}: {name}: not a tag: {tag}"),
            BadCommit { by, name, commit } => write!(f, "{by}: {name}: not a commit's full name: {commit}"),
            NotAnObject { of, key } => write!(f, "{of}: \"{key}\" is not an object"),
            NotARange { range } => write!(f, "not a version range: \"{range}\""),
            NoLowerBound { range } => write!(f, "a version range needs a lower bound, ^, >= or a version: \"{range}\""),
            NotASource { url } => write!(f, "not an https://, ssh://, file:// or user@host:path URL: {url}"),
            NoTag { name, tag, url } => {
                if let Some(name) = name {
                    write!(f, "{name}: ")?;
                }
                write!(f, "no tag {tag} in {url}")
            }
            NoVersion { name, url, range } => write!(f, "{name}: no version tag of {url} satisfies {range}"),
            Conflict { name, requirements } => {
                write!(f, "conflicting requirements for {name}:")?;
                requirements.iter().try_for_each(|r| match r.how {
                    "path" => write!(f, "\n  {} requires the member {}", r.by, r.spec),
                    _ => write!(f, "\n  {} requires {} {} of {}", r.by, r.how, r.spec, r.git),
                })
            }
            OtherName { by, name, url, named } => write!(f, "{by} requires {name} of {url}, whose tlasm.json names it {named}"),
            NotAModule { package, path } => write!(f, "{package}: not a module's path: {path}"),
            NotAFile { package, path } => write!(f, "{package}: not a file's path: {path}"),
            NotAnOtherFile { package, path } => write!(f, "{package}: \"files\" lists what is not a module's: {path}"),
            NoModules { package, url } => {
                write!(f, "{package}: {url} gives no module: no \"modules\", and no .tla file in modules/ or its root")
            }
            MissingFile { package, path, url, commit } => write!(f, "{package}: {path} is not in {url} at {commit}"),
            SameModule { first, second, file } => write!(f, "{first} and {second} both give module file {file}"),
            ModuleTwice { package, file } => write!(f, "{package} gives {file} twice"),
            NoLock => f.write_str("there is no tlasm.lock; run manyan -lock"),
            OutOfDate => f.write_str("tlasm.lock is out of date with tlasm.json; run manyan -lock"),
            BadLockEntry { name } => write!(f, "tlasm.lock: a bad entry for {name}"),
            Unreachable { name } => {
                write!(f, "tlasm.lock: {name} is a file:// package, which tlasm.json has no way to reach")
            }
            TagMoved { package, tag, url, from, to } => {
                write!(f, "{package}: tag {tag} of {url} moved from {from} to {to}; to take it, delete tlasm.lock and run manyan -sync")
            }
            Hash { package, url, commit, locked, found } => {
                write!(f, "{package}: the files of {url} at {commit} do not have tlasm.lock's hash {locked}, but {found}")
            }
            WorkspaceNeedsTwo => f.write_str("tlasm.json: a \"workspace\" needs \"tlasm\": 2"),
            PathNeedsTwo { manifest } => write!(f, "{manifest}: a path dependency needs \"tlasm\": 2"),
            BadWorkspace => f.write_str("tlasm.json: \"workspace\" takes a \"members\" array, and an \"exclude\" one if wanted"),
            NotUnderRoot => f.write_str("tlasm.json: \"workspace\" lists what is not a path under the root"),
            NoMemberManifest { dir } => write!(f, "workspace member {dir} has no tlasm.json"),
            NestedWorkspace { dir } => write!(f, "{dir}/tlasm.json: a workspace member cannot have a \"workspace\""),
            MemberLock { dir } => write!(f, "{dir}/tlasm.lock: a workspace has one lock, at its root; delete this one"),
            SameName { first, second, name } => write!(f, "{first} and {second} are both named {name}"),
            PathInPackage { by, name } => write!(f, "{by}: {name}: a package from git cannot take one by path"),
            BadPathDependency { by, name } => write!(f, "{by}: {name} takes \"path\", with \"version\" if wanted"),
            PathNeedsWorkspace { by, name } => write!(f, "{by}: {name}: a path dependency needs a workspace that lists both"),
            NotAMember { by, name, path } => write!(f, "{by}: {name}: {path} is not a member of the workspace"),
            OwnPackage { by, name } => write!(f, "{by}: {name} is the package itself"),
            RootNeedsName { by, name } => write!(f, "{by}: {name}: the workspace's root needs a \"name\" to be a dependency"),
            VersionNotString { by, name } => write!(f, "{by}: {name}: \"version\" is not a string"),
            MemberVersion { by, name, range, is } => {
                write!(f, "{by} requires version {range} of {name}, which is {}", is.as_deref().unwrap_or("not given"))
            }
            NotAMemberFile { package, file, dir } => write!(f, "{package}: {file} is not a file of {dir}"),
            MemberHash { package, dir, locked, found } => {
                write!(f, "{package}: the files of {dir} do not have tlasm.lock's hash {locked}, but {found}")
            }
            DirNeedsWorkspace { dir } => write!(f, "{dir}: a path dependency needs a workspace that lists both"),
            DirNotMember { dir } => write!(f, "{dir} is not a member of the workspace"),
            DirNeedsName { dir } => write!(f, "{dir}: the workspace's root needs a \"name\" to be a dependency"),
            Unlisted { path } => write!(f, "{path}: not a member of the workspace above it"),
            InBoth { path, name } => write!(f, "{path}: {name} is in both \"dependencies\" and \"devDependencies\""),
            NoDependency { path, name } => write!(f, "{path}: no dependency {name}"),
        }
    }
}

/// What a command did, told as it does it.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum Event {
    /// A file of tlasm_modules that no package gives.
    Removed {
        path: String,
    },
    /// A locked file that had other contents.
    Restored {
        path: String,
    },

    /// A member's file copied where the system makes no symlink.
    Copied {
        path: String,
        member: String,
    },
    UpToDate {
        packages: usize,
    },
    LockUpToDate,
    Installed {
        packages: usize,
    },
    Locked {
        packages: usize,
    },
    /// A package a new lock gains, at a tag or a commit.
    Gained {
        name: String,
        at: String,
    },
    Dropped {
        name: String,
        at: String,
    },
}

impl fmt::Display for Event {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Event::*;
        let s = |n: &usize| if *n == 1 { "" } else { "s" };
        match self {
            Removed { path } => write!(f, "tlasm: removed {path}, which is not in tlasm.lock"),
            Restored { path } => write!(f, "tlasm: restored {path}, which did not match tlasm.lock"),
            Copied { path, member } => {
                write!(f, "tlasm: copied {path}, as this system makes no symlink: run manyan -sync after editing {member}")
            }
            UpToDate { packages: n } => write!(f, "tlasm: {n} package{} up to date", s(n)),
            LockUpToDate => f.write_str("tlasm: tlasm.lock is up to date"),
            Installed { packages: n } => write!(f, "tlasm: installed {n} package{}", s(n)),
            Locked { packages: n } => write!(f, "tlasm: locked {n} package{}", s(n)),
            Gained { name, at } => write!(f, " + {name} {at}"),
            Dropped { name, at } => write!(f, " - {name} {at}"),
        }
    }
}
