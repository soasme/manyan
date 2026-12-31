# tlasm: the TLA+ spec manager

tlasm declares which TLA+ modules a project takes from git repositories and
puts them in one directory that TLA+ tools can search. This document is the
standard. Any tool may implement it. Manyan is one client.

There is no registry. A package is a git repository, and its versions are
its tags.

The format a client must read and write, as numbered requirements that
`tests/tlasm-conformance` checks, is
[tlasm-format.md](tlasm-format.md).

The intended design of manyan's commands, through crashes, failures and
commands run at once, is in [specs/tlasm](../specs/tlasm/Tlasm.tla). manyan
does not keep all of it yet: see
[#1653](https://github.com/soasme/manyan/issues/1653),
[#1654](https://github.com/soasme/manyan/issues/1654),
[#1664](https://github.com/soasme/manyan/issues/1664),
[#1674](https://github.com/soasme/manyan/issues/1674),
[#1675](https://github.com/soasme/manyan/issues/1675) and
[#1690](https://github.com/soasme/manyan/issues/1690).

## Files

A project has, in one directory, its root:

| file | written by | commit it |
|---|---|---|
| `tlasm.json` | you, or a client | yes |
| `tlasm.lock` | a client | yes |
| `tlasm_modules/` | a client | no |

Both files are UTF-8 JSON. A client finds the project of a directory or
file in the nearest directory at or above it that has a `tlasm.json`.

## The manifest: tlasm.json

```json
{
  "tlasm": 1,
  "name": "paxos",
  "version": "1.2.0",
  "modules": ["spec/Paxos.tla", "spec/Quorums.tla"],
  "dependencies": {
    "CommunityModules": {"git": "https://github.com/tlaplus/CommunityModules", "version": ">=202612160103"},
    "raft": {"git": "git@github.com:someone/raft-tla.git", "tag": "paper-2024"},
    "bits": {"git": "https://example.org/bits.git", "commit": "0123456789abcdef0123456789abcdef01234567",
             "modules": ["src/Bits.tla"]}
  },
  "models": [{"spec": "spec/MCPaxos.tla", "config": "spec/MCPaxos.cfg"}]
}
```

Only `tlasm` is required.

`backends`, which no package needs, maps the id of a model checker to the
version a client that runs checkers uses for this project, and the release
of tlaplus-mc-standalone that has it:
`"backends": {"tlc": {"version": "1.8.0", "release": "20261223", "sha256": {"macos-arm64": "..."}}}`,
where `sha256` has the hash of the archive for each system.
Manyan's `-backend` reads it
([backends.md](backends.md)); other clients ignore it, as they do any field
they do not know.

- `tlasm` is the version of this standard, the integer 1.
- `name` is the package's name. It matches `[A-Za-z0-9][A-Za-z0-9_.-]*`.
- `version` is the package's version, for people to read. The git tag, not
  this field, is what a client resolves.
- `modules` lists the files a user of the package gets. List every module
  the package's modules need that is neither a standard module nor a
  dependency's, helper modules too.
- `dependencies` maps a package name to where it comes from. A name must
  equal the `name` of the package's own manifest, if it has one.
- `files` lists what else a user of the package gets, as a jar of Java
  overrides: paths of files not named `.tla`. They come with the package
  whatever a dependency's `modules` says, into `tlasm_modules/` by their file
  names, unique there as modules' are, and the lock lists and hashes them
  with the modules. A sync removes one only as the old lock listed it.
  [`-backend tlc`](backends.md) puts the `.jar` files on TLC's class path.
- `devDependencies` are dependencies of the project's own work alone, as
  what only a model-checking module needs: the same entries, read from the
  root manifest only. They are resolved, locked and installed with
  `dependencies`, under the same one-version rule, so they can raise a
  shared package's version for the project and not for its users. A name
  may not be in both.
- `models` lists the package's own tests: a root module and its
  configuration file. `config` defaults to the module's path with `.cfg`.
  [`manyan -test`](#test) checks them. `result` is what the check must give:
  `success` (the default), `assumption failure`, `deadlock failure`,
  `safety failure` or `liveness failure`, as in the
  [tlaplus/Examples manifest](https://github.com/tlaplus/Examples/blob/master/manifest-schema.json).
  `options` is a list of checker options, of `-deadlock`, `-workers N`,
  `-simulate num=N` and `-depth N`, each word an element.

A path is relative to the package's root, uses `/`, has no empty, `.` or
`..` component, and names a regular file (not a symbolic link). A module
path ends in `.tla`, and the module's name, its file name without `.tla`,
matches `[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*`.

### A dependency

`git` is required, with exactly one of `version`, `tag` and `commit`.

- `git` is an `https://` or `ssh://` URL, or `user@host:path`. A `file://`
  URL is allowed in the root manifest, and in the manifest of a package
  that was itself fetched from a `file://` URL. A client refuses anything
  else, so a manifest cannot make git run a program. No part of it, split
  at `/`, `:` and `@`, starts with `-`, and neither does a tag or a part
  of a module path: git and ssh would take it as an option. A client also
  puts `--` before the arguments of each git command it runs, and lets git
  use no transport but `file`, `https` and `ssh`
  (`GIT_ALLOW_PROTOCOL=file:https:ssh`).
- `version` is a version range.
- `tag` is the name of a git tag, taken exactly, without white space or `:`.
- `commit` is a commit's full hexadecimal object name.
- `modules`, optional, lists the files to take from the package, replacing
  what the package says. The root manifest's list wins. Other lists for the
  same name must be equal.

### Which files a package gives

The first of:

1. `modules` in the dependency;
2. `modules` in the package's `tlasm.json`;
3. every `*.tla` file directly in the package's `modules/` directory, if it
   has one;
4. every `*.tla` file directly in the package's root.

A repository therefore needs no `tlasm.json` to be a package. If it has
neither a manifest nor any such file, that is an error.

### Versions and ranges

A tag is a version tag if it is one to three decimal numbers separated by
`.`, after an optional `v`: `v1.4.2`, `2.0`, `202612160103`. Missing numbers
are 0, and versions compare number by number. Other tags, pre-releases
such as `v2.0.0-rc1` among them, are reachable only through `tag`. If two
tags of a repository are the same version, the one that starts with `v`
is that version, and after that the first in byte order.

A range is one or more comparators separated by spaces, all of which must
hold:

| comparator | holds for |
|---|---|
| `1.4.2` | that version |
| `>=1.4.2`, `<2.0.0` | as written |
| `^1.4.2` | `>=1.4.2 <2.0.0` |
| `^0.4.2` | `>=0.4.2 <0.5.0` |

A range must have a lower bound: a `^`, `>=` or exact comparator.

## Workspaces

A repository with several packages can lock them together. Its root
manifest lists them:

```
repo/
  tlasm.json          {"tlasm": 2, "workspace": {"members": ["specs/*"], "exclude": ["specs/draft"]}}
  tlasm.lock          the only lock
  tlasm_modules/      git packages' files; links to members' files
  specs/common/tlasm.json   {"tlasm": 1, "name": "common", "version": "1.2.0"}
  specs/paxos/tlasm.json    {"tlasm": 2, "name": "paxos", "dependencies": {
                              "common": {"path": "../common", "version": "^1.0.0"}}}
```

- `workspace.members` is a list of directories under the root. In one, `*`
  matches any characters of one component, but not the `.` that begins one;
  every other character is itself. A `*` match with no `tlasm.json` is
  skipped; a directory named without `*` must have one. `workspace.exclude`
  is a list of such patterns too.
- The root may also be a package. A member cannot have a `workspace`, and no
  two of them the same `name`.
- A client finds the project of a directory in the nearest `tlasm.json` at
  or above it. If the first `tlasm.json` with a `workspace` above that one
  lists its directory, the project is that workspace.
- A workspace has one `tlasm.lock` and one `tlasm_modules/`, at its root. A
  member with its own `tlasm.lock` is an error. Every member's
  `dependencies` and `devDependencies` are requirements, as the root's are,
  under the one-version rule, and may use `file://`. The root's `modules`
  list wins over a member's.
- `add` and `remove` edit the manifest of the directory they run in. `add`
  takes a member too, as a path that starts with `.` or `/`. `-test` runs
  the models of the project it is run in, and from the root also each
  member's.
- A check, and Manyan's `-backend`, use the root's `tlasm_modules/`; its
  `backends`; and, for jars, what any member names directly.

### A path dependency

`{"path": "../common"}`, relative to the manifest it is in, names a member,
or the root if it has a `name`. `modules` and `version` are optional;
`version` is a range that the member's `version` must satisfy. It takes no
`git`, `tag` or `commit`. A package fetched with git cannot have one.

The member gives the files a git package would ([which files a package
gives](#which-files-a-package-gives)), read from the working tree; each is a
regular file.

### The member link

For each file of a path package, `tlasm_modules/NAME` is a symbolic link
whose target is the text `../PATH/FILE`, or `../FILE` where `PATH` is `.`:
`PATH` is the member's directory from the root, `FILE` the file's path in
it, both with `/`. An edit of the member is so read at once. Where the
system makes no symbolic link (Windows without Developer Mode or
administrator rights), or makes only one that Windows programs cannot open
(Cygwin's, so the `manyan` program on Windows always copies), the client
writes a copy of the file instead and says, on each sync that writes one:

```
tlasm: copied tlasm_modules/NAME, as this system makes no symlink: run manyan -sync after editing PATH
```

A copy is as good as a link only where no link can be made. A git package's
file is never a link: a sync replaces one.

### Version 2

A manifest with a `workspace` or a path dependency says `"tlasm": 2`, and so
does a workspace's lock: a client of version 1 would ignore `workspace`,
lock the root's dependencies alone, and remove the members' modules.

## Resolution

A project gets at most one version of each package, because TLA+ module
names are global.

1. Start with the root manifest's dependencies as the requirements.
2. Take each requirement to a commit, once:
   - a range: the lowest version tag of its repository that satisfies it;
   - a tag: the commit the tag points to (an annotated tag is peeled);
   - a commit: itself.

   Read the manifest at that commit, if any, and add its dependencies to
   the requirements. Repeat until every requirement has been taken.
3. For each name, over all the requirements reached, including those of
   versions not selected:
   - all requirements must name the same source (see below);
   - if any requirement is a `tag` or a `commit`, all of those must be the
     same commit, which is selected. If any requirement of the name is a
     range, that commit must have a version tag that satisfies every range,
     the requirement's tag if it is one;
   - otherwise the highest of the commits' versions is selected, and it
     must satisfy every range.
4. The selected commits are the project's packages. Their files must not
   include two modules of the same name, or of names that differ only in
   case, which many file systems cannot hold side by side.

A range is therefore a minimum: resolution never takes a newer version than
some manifest asks for, and the result does not depend on the order of the
requirements or on the day, as long as tags do not move. To upgrade a
dependency, raise its range.

TLA+ has one namespace of modules, so two packages that give a module of the
same name cannot be used together. A client fails and names both packages:

```
tlasm: graphs and nets both give module file Utils.tla
```

Take fewer files from one of them with the dependency's `modules`.

Two URLs are the same source if they are equal after removing a trailing
`/` and `.git`, and writing `https://host/path`, `ssh://user@host/path` and
`user@host:path` as `host/path`.

A client reports a conflict with the name, and every requirement of that
name with who required it:

```
tlasm: conflicting requirements for seqs:
  the project requires version ^2.0.0 of https://example.org/seqs
  graphs 1.1.0 requires version ^1.0.0 of https://example.org/seqs
```

It also fails, naming the culprit, on a range no tag satisfies, a tag or
commit the repository does not have, two packages that give the same
module name, and a manifest it cannot read.

## The lock file: tlasm.lock

```json
{
  "tlasm": 1,
  "requires": {"seqs": {"git": "https://example.org/seqs", "version": "^1.0.0"}},
  "packages": {
    "seqs": {
      "git": "https://example.org/seqs",
      "commit": "0123456789abcdef0123456789abcdef01234567",
      "tag": "v1.0.0",
      "files": ["modules/A.tla", "modules/B.tla"],
      "hash": "sha256:038895c4e99cbe51dda51b326dc7b0177d35e2f62b776b0f60601c9afa04a1f1"
    }
  }
}
```

`requires` is a copy of the root manifest's `dependencies` as they were when
the lock was written. `packages` has one entry per package: its source, the
commit, the tag if one was used, the module files as paths in its
repository, and the hash of those files.

### The hash

Take each file's bytes as git stores them (`git cat-file blob
COMMIT:PATH`), not as a checkout writes them, which may change line
endings. For each file, in the byte order of the file names without
directories, write one line: the SHA-256 of its bytes in lowercase
hexadecimal, two spaces, the file name, a newline. The hash is `sha256:`
and the SHA-256 of those lines. It is what
`sha256sum A.tla B.tla | sha256sum` prints for `tlasm_modules`.

The hash above is that of two files, `A.tla` holding
`---- MODULE A ----`, newline, `====`, newline, and `B.tla` likewise.

## Commands

A client has four commands, and manyan has `-test` besides. Their names and meanings follow [uv](https://github.com/astral-sh/uv)'s
`add`, `remove`, `lock` and `sync`.

| command | manyan | does |
|---|---|---|
| add | `manyan -add [-dev] URL[@TAG]`, or a member's `DIR` | write the dependency into `tlasm.json` (`-dev`: its `devDependencies`), lock, sync |
| remove | `manyan -remove NAME` | delete the dependency from `tlasm.json`, lock, sync |
| lock | `manyan -lock` | write `tlasm.lock` from `tlasm.json`, install nothing |
| sync | `manyan -sync` | lock, then make `tlasm_modules/` match the lock |

manyan's four commands, and its `-backend-pin`, hold a lock of the project's
directory (`flock`, which adds no file) while they run. Other clients may not. A second one on the same project
prints `tlasm: waiting for another command on this project` and waits.

`--locked` and `--frozen` are uv's, written `-locked` and `-frozen`:

- `-sync -locked` and `-lock -locked` fail, changing nothing, if the lock is
  missing or out of date. A continuous integration run uses this.
- `-sync -frozen` installs the lock as it is, without comparing it with the
  manifest. It fails if there is no lock, and on a broken lock, which it does
  not install as an empty one: tlasm removes nothing it cannot show it put there. A lock with no package at all,
  where the manifest of the root or a member requires one, fails too.

### Backends

`sync` also installs the root's pinned `backends`, each by its `sha256` for this
system: other bytes, or another build installed under the same name and version,
fail it. `lock` and `sync` record the pins in `tlasm.lock`, under `backends`,
with every system's hash. `-locked` and `-frozen` install what the lock records,
and `-locked` fails where that differs from `tlasm.json`. An entry
0.39.0's `-backend-pin` wrote, with no `version`, is its pin's where the hashes
are the same, and a pin such a lock has no entry of is read as in a lock with no
`backends`. A lock with no
`backends`, as one made before 0.39.0, passes both and installs none, and
`-locked` says so. A pin with no hash for this system is never installed: `sync`
says so and goes on, `-locked` and `-frozen` fail. A failed `sync` changes
neither `tlasm.lock` nor `tlasm_modules/`; a build it had already installed
stays. manyan's `-sync` needs a system with fork.

A lock with no package for a name in its `requires` or `devRequires`, a
workspace member's included, as a
bad merge can leave, is broken: every command that reads it fails with
`tlasm.lock: no package for NAME, which it requires; delete tlasm.lock and
run manyan -sync`, and changes nothing.

A lock is **out of date** when its `requires` differs from the manifest's
`dependencies`, or its `devRequires`, absent when empty, from the
`devDependencies`. A client rewrites a lock only then. A moved tag or a new
release therefore changes nothing until the manifest changes.

`add` without a tag takes the highest version tag, or the head commit if
there is none. It writes `^X.Y.Z` for a three-number tag, `>=` for a
shorter one, `tag` for another tag and `commit` for a commit. Running it
again for a dependency replaces it, which is how to upgrade.

### Lock

Locking resolves, fetches the files and records their hash. A tag that the
old lock had at another commit, from the same source, is an error: a tag
moved. Deleting `tlasm.lock` and syncing accepts the move.

### Sync

A sync puts the lock's files in `tlasm_modules/` and takes out the files it
installed that the lock no longer has. It removes nothing else.

1. If every file is there with the lock's hash and there is nothing to take
   out, do nothing. This needs no network, and works offline.
2. Otherwise fetch each locked commit and check its files against the
   lock's hash. Only when all match, write the files that differ, then delete
   the files to take out. The client names each file it restores that the
   lock already pinned, and each file it deletes that no lock had.

A client records what it installs in `tlasm_modules/.tlasm-installed`:

```json
{"tlasm": 1, "files": {"Lib.tla": ["<sha256 of the file>"],
                       "Common.tla": ["link:../specs/common/Common.tla"]}}
```

A sync that finds nothing to do records the files it has just checked
against the lock's hashes, so an install that an older client left with no
record gets one. A command writes its record last: one that cannot be written is
a warning on standard error, not a failure. A record that cannot be read as
above is likewise a warning, and is taken as no record.

A file that the lock does not have is taken out only if it is still what the
record says, or if the old lock lists it and the files of its package still
have the old lock's hash. Any other module, jar or listed file stays, and the
client names it: one of your own, one you edited, or one that an older client
installed and the lock dropped before any sync recorded it.

A `tlasm_modules/` that is not a directory, such as a link to one, or that
holds a link leading out of the project, is refused: nothing is written or
removed through a link.

A failed command changes nothing. `tlasm_modules/` is generated: an edit to a
file of the lock is lost at the next sync. To change a dependency, change its
repository and depend on the change.

A locked commit is fetched by its name, so a tag that moves or is deleted
does not affect a sync. A commit that its repository no longer has is an
error. A project that must survive that can commit `tlasm_modules/`.

### Test

`manyan -test` checks each of the root package's `models` in order, prints
a line for each, with the report of one that did not give its `result`, and
fails if any did not. A dependency's models are not run. It writes nothing.
No `models`, an entry it cannot run, or a `tlasm.lock` or `tlasm_modules/`
that does not match `tlasm.json` is an error before any model runs; a
project with no dependencies needs no lock.

A model's spec finds the package's own modules wherever it lies: after its
own directory and before `tlasm_modules/`, `-test` searches the directories
of the package's `modules`, else `modules/`, else its root.

## The directory

`tlasm_modules/` holds every package's module files, side by side, each
under its file name. A tool finds module `M` as `tlasm_modules/M.tla`.

A client that checks a module looks for a module it names in this order:
beside the module, then in the library directories the user gives it, then
in `tlasm_modules/` of the module's project, then among its standard
modules.

Tools that know nothing of tlasm take the directory as a library path:

| tool | how |
|---|---|
| TLC, SANY | `java -DTLA-Library=tlasm_modules -cp tla2tools.jar tlc2.TLC Spec` |
| Manyan | finds it itself; `-DTLA-Library=` also works |
| TLAPS | `tlapm -I tlasm_modules Spec.tla` |
| TLA+ Toolbox | File > Preferences > TLA+ Preferences > TLA+ library path locations |
| VS Code TLA+ extension | the `tlaplus.moduleSearchPaths` setting |

Apalache 0.63.0 has no option for a library directory: it looks beside the
spec and among its own modules. Copy the files beside the spec.

## Conformance

Manyan's C program and its Python and Rust packages each implement
this standard, and behave as one: a project is moved from one to another
with no file changed. The packages run no `git`, `curl` or `tar`; the C
program may ([Fetching](#fetching-in-the-c-program)). `tests/tlasm.py MANYAN --impl c|python|rust` is the suite
each must pass. The npm package (`manyan-wasm`) installs nothing: it checks
with the `tlasm.json` and `tlasm_modules/` the others installed, and `-add`,
`-remove`, `-lock`, `-sync` and `-test` print that the native build runs them
(`pip install manyan`) and exit 255.

What must be the same:

- **Arguments**: the [commands](#commands) above and no others. Anything
  else prints a line that starts `usage:`, or has it.
- **Exit status**: 0, or 255 for any error. A command that fails changes
  nothing.
- **Messages**: the C program's, word for word. An error is a line
  `tlasm: ...` on standard error. What a command did goes to standard
  output:
  `tlasm: installed N packages`, `tlasm: locked N packages`,
  `tlasm: N packages up to date`, `tlasm: tlasm.lock is up to date`
  (`1 package`), then ` + NAME TAG` for each package a new lock gains and
  ` - NAME TAG` for each it drops (the first 12 characters of the commit
  where there is no tag), and `tlasm: restored PATH, which did not match
  tlasm.lock` and `tlasm: removed PATH, which is not in tlasm.lock` as a
  sync does them, and `tlasm: kept PATH, which is not in tlasm.lock: tlasm
  cannot show that it installed it`.
- **Reading JSON**: RFC 8259, to a depth of 64. A byte order mark, anything
  after the value, or a value that is not an object is an error.
- **Writing JSON**: `tlasm.json` and `tlasm.lock` are written with two
  spaces a level and a newline at the end; each member or element on its own
  line, but an array with no object or array in it, an empty object and an
  empty array on one line and with no spaces, as `["a.tla","b.tla"]`. A
  manifest keeps its members' order and the fields a client does not know.
  Numbers are written as they were read. Strings are written in UTF-8 with
  `\b \t \n \f \r \" \\` for those characters, `\u00XX` for other
  control characters, and no other escape.
- **The lock's order**: `tlasm`, `requires`, `devRequires` if not empty,
  `members` if not empty, `packages`; in a package `git`, `commit`, `tag` if
  there is one, `files`, `hash`, or for a path package `path`, `version` if
  the member has one, `files`, `hash`. `members` maps a member's directory,
  in byte order, to its `requires` and `devRequires`, each if not empty; a
  member with neither is left out. In a workspace `requires` and
  `devRequires` are the root's. Packages are in the order their first requirement was reached: the
  manifest's `dependencies`, then its `devDependencies`, then those of each
  requirement in turn; a workspace's members after the root, in the byte
  order of their directories. `files` are in the byte order of their file names.
- **Out of date**: a lock is, too, when a path package's `version`, `files`
  or `hash` are not what its member's directory now gives. `-sync` and
  `-lock` then resolve again; `-locked` fails; `-frozen` fails unless the
  files have the lock's hash.
- **Workspace messages**: ` + NAME PATH` and ` - NAME PATH` for a path
  package, and these errors:
  `tlasm.json: a "workspace" needs "tlasm": 2`,
  `tlasm.json: "workspace" takes a "members" array, and an "exclude" one if wanted`,
  `tlasm.json: "workspace" lists what is not a path under the root`,
  `workspace member DIR has no tlasm.json`,
  `DIR/tlasm.json: a workspace member cannot have a "workspace"`,
  `DIR/tlasm.lock: a workspace has one lock, at its root; delete this one`,
  `DIR/tlasm.json: a path dependency needs "tlasm": 2`,
  `DIR and DIR are both named NAME`,
  `BY: NAME: a package from git cannot take one by path`,
  `BY: NAME takes "path", with "version" if wanted`,
  `BY: NAME: a path dependency needs a workspace that lists both`,
  `BY: NAME: PATH is not a member of the workspace`,
  `BY: NAME is the package itself`,
  `BY requires NAME of DIR, whose tlasm.json names it OTHER`,
  `BY: NAME: the workspace's root needs a "name" to be a dependency`,
  `BY requires version RANGE of NAME, which is VERSION` (`not given`),
  `NAME: FILE is not a file of DIR`,
  `NAME: the files of DIR do not have tlasm.lock's hash HASH, but HASH`,
  `DIR: a path dependency needs a workspace that lists both`,
  `DIR is not a member of the workspace`,
  `DIR: the workspace's root needs a "name" to be a dependency` (the three of
  `add DIR`), `PATH: not a member of the workspace above it`,
  and in a conflict `  BY requires the member DIR`. `BY` is `the project`
  for the root and `member DIR` for a member.
- **Resolution** and **the hash**: as [above](#resolution).
- **Fetching**: `file://`, `https://` and SSH sources, a commit by its name,
  and from a server that gives none by name, all its branches and tags. A
  file is taken as git stores it.

## Fetching in the C program

A package on `https://github.com/OWNER/NAME` or `https://gitlab.com/PATH`
is read without git: its tags and `HEAD` from the repository's ref
advertisement, and a commit's files from the host's `.tar.gz` archive of it.
The lock file is the same either way.

Every other source (`ssh://`, `user@host:path`, `file://`, any other host)
is read by running `git`, with its configuration: credential helpers,
`url.insteadOf`, proxies. So is a package on those two hosts when its
archive will not do: the request fails, the archive is not whole (a tar
ends in two blocks of zeros), a file is not in it, or a
`.gitattributes` of the commit would change what an archive holds
(`export-subst`, `export-ignore`, `eol`, `ident`,
`working-tree-encoding`). A `.gitattributes` may leave itself out of the
archive, so for each directory read that the archive gives none for, the host
is asked whether the commit has one; where it does, or cannot be asked, `git`
is run. Where `git` is not on `PATH`, that is an error
naming the source.

git's own configuration does not reach the archive requests: `insteadOf`
and `http.proxy` apply only once git is run. The usual proxy variables, such
as `https_proxy`, apply to both.

A private repository on the two hosts is read with `GITHUB_TOKEN` or
`GITLAB_TOKEN`, if set, or with the login in `~/.netrc` for the host.
Without either, it is left to git.

`MANYAN_TLASM_FORGE` takes the place of `https:/` in the two hosts'
addresses, for tests: `file:///dir` reads `/dir/github.com/...`. No token is
sent to it.

## CommunityModules

[CommunityModules](https://github.com/tlaplus/CommunityModules) is a tlasm
package as it is. Its modules are in `modules/`, and its release tags, like
`202612160103`, are versions:

```json
"CommunityModules": {"git": "https://github.com/tlaplus/CommunityModules", "version": ">=202612160103"}
```

Its releases promise no compatibility, so a range is `>=` and not `^`.

A tlasm package is TLA+ source. Some CommunityModules operators are
overridden in Java, and TLC uses the overrides only with
`CommunityModules-deps.jar` on its class path. Manyan computes most of them
itself ([std.md](std.md#communitymodules) lists which), `IOUtils`' with
`-allow-io`. Of the rest, `CBOR`'s four operators fail under Manyan, whose
`CBOR` has only their definitions, and `GraphViz`'s `DotDiGraph` is `TRUE`
there and not the graph's text. The others work from their definitions,
which may be slow. The modules ending
in `Theorems` and `_proofs` extend modules of the TLAPS library, which must
be on the search path to load them.

Jars remain the way to ship Java overrides. tlasm does not fetch or build
them.

## Where this follows other package managers, and where it differs

Sam Boyer's [So you want to write a package
manager](https://medium.com/@sdboyer/so-you-want-to-write-a-package-manager-4ae9c17d9527)
describes a project's code, its manifest, its lock and the dependency code,
with commands that each keep some of them in step. tlasm follows it here:

- The lock is computed from the manifests, and `tlasm_modules/` holds the
  code the lock names.
- Each command has a narrow job: `lock` leaves the directory alone, and
  `sync -frozen` leaves the manifest and the lock alone.
- Commit the manifest and the lock, not `tlasm_modules/`.

Choices of tlasm's own along the same lines: the lock records what it was
made from (`requires`), dependencies' lock files are ignored, and the lock
pins commits and hashes because tags can move.

It differs here:

- There is no solver. A range is a minimum and the highest minimum wins, as
  in Go. The result is the same without a lock, conflicts are explained by
  listing the requirements, and another client is short to write. The cost:
  you do not get new releases until you ask.
- Nothing is derived from the project's code. tlasm does not read `EXTENDS`
  to find or check dependencies: a missing module is the checker's error.
- There is no registry, cache or mirror. A package that disappears from its
  host cannot be fetched.
- A project has one version of each package, because TLA+ module names are
  global. Renaming modules to allow two would change what a spec means.

The commands are uv's, fewer: there is no `upgrade`, since adding again
upgrades, and no `run`, since a checker reads `tlasm_modules/` itself and
does not sync it first.

## Versioning of this standard

`tlasm` in both files is an integer, at most 2 (see [Version 2](#version-2)).
A client refuses a file whose number is greater than it knows. It ignores fields it does not know, and keeps them
when it rewrites a manifest. A change that an older client would get wrong
by ignoring it raises the number.
