# tlasm format 1

This is the format of `tlasm.json`, `tlasm.lock` and `tlasm_modules/`, for a
program that reads or writes them: a checker, an editor, a CI step. It says
what a client must do to read and write the same projects as Manyan's
`tlasm`, and nothing of how Manyan does it. [tlasm.md](tlasm.md) is the user's
guide, with the commands and what Manyan adds (workspaces, models, backends).

The words **must**, **must not** and **may** are RFC 2119's. Each requirement
has a number, `[F12]`, and a case in
`tests/tlasm-conformance` that a client passes or
fails. A requirement for a client "that reads archives" is checked only
against a client that does; the case says so. The format's design, through
crashes and commands run at once, is [specs/tlasm](../specs/tlasm/Tlasm.tla);
where it and this document differ, one is wrong: file an issue.

The version of this format is the integer 1. A manifest or lock that needs a
feature of a later one says a greater number (workspaces and path
dependencies are 2; see [tlasm.md](tlasm.md#version-2)).

## Files

A project is the directory that holds `tlasm.json`. A client finds the project
of a directory in the nearest directory at or above it that has one. The
project holds `tlasm.json` (written by people and clients), `tlasm.lock`
(written by clients) and `tlasm_modules/` (written by clients, not
committed).

**[F1]** Both files are UTF-8 JSON as RFC 8259 defines it, read whole. A client must refuse, changing nothing, a file that

- starts with a byte order mark;
- holds anything after the value, a NUL byte included wherever it is (a NUL
  inside a string is `\u0000`);
- is not an object;
- has a member name twice in an object;
- nests more than 64 arrays and objects, the top object counted.

A string that is not valid UTF-8, or a `\ud800` that is no half of a pair, is
not specified: a client may refuse it, or keep it. If it keeps it, a rewrite
writes back what it read, whole, and does not cut a key or a string at a NUL.

**[F2]** The `tlasm` field is an integer, written as plain digits: a client
must refuse `1.0` and `1e0`. A client must refuse a file whose
number is greater than it knows. It must ignore a field it does not know, and
keep it when it rewrites that file: the unknown members of the manifest, of
the lock, of each package of it, and of a dependency that `add` rewrites, in
their place after the known ones.

**[F3]** A client writes the two files in one form, so that another client
reads and rewrites them with no change: two spaces a level, a newline at the
end, each member or element on its own line, except that an array with no
object or array in it, an empty object and an empty array are on one line
without spaces (`["a.tla","b.tla"]`). Strings are UTF-8, with `\b \t \n \f \r
\" \\` for those characters, `\u00xx`, lowercase hex, for other control characters, and no
other escape. Numbers are written as read. A manifest keeps its members'
order.

A client writes a file by writing a new one beside it and renaming it, and
removes the new one if it fails. A file that is a symbolic link is written
through: the new file is made beside the link's target and renamed over it,
and the link stays. An existing file keeps its mode.

## The manifest: tlasm.json

| field | type | |
|---|---|---|
| `tlasm` | integer | required |
| `name` | string, `[A-Za-z0-9][A-Za-z0-9_.-]*` | the package's name, optional |
| `version` | string | for people to read; a client resolves tags, not this |
| `modules` | array of paths | the files a user of the package gets |
| `files` | array of paths | what else it gives: files that are not `.tla` |
| `dependencies` | object, name to dependency | |
| `devDependencies` | object, name to dependency | read from the root manifest only; a name may not be in both |
| `models`, `backends`, `workspace` | | Manyan's: [tlasm.md](tlasm.md) |

**[F4]** A **path** is relative to the package's root, uses `/`, has no empty,
`.` or `..` component, no component that starts with `-`, no `\`, and
names a regular file. A module's path ends in
`.tla`, and its name, the file name without `.tla`, matches
`[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*`. A client must refuse a manifest with
any other path in `modules` or `files`.

A **dependency** is an object with `git`, which is required, and exactly one
of `version`, `tag` and `commit`, and `modules` if wanted:

- `version` is a [range](#versions-and-ranges); `tag` is a tag's name, taken
  exactly, with no white space and no `:`; `commit` is a full hexadecimal
  object name.
- `modules` replaces the files the package says it gives. If several
  requirements of one package list `modules`, the root manifest's list wins;
  else the lists must be equal, element by element in order, or the client
  must refuse the conflict.

**[F5]** `git` is an `https://` or `ssh://` URL, or `user@host:path`, or a
`file://` URL in the root manifest (and in the manifest of a package fetched
from a `file://` URL). A client must refuse any other, any with a space or `::`, and any whose
parts, split at `/`, `:` and `@`, start with `-`, and a `tag` that starts
with `-`. A client must not run a program a manifest names.

**[F6]** A client must refuse a dependency with none or several of
`version`, `tag` and `commit`, a bad range, a `commit` that is not a full
name in lowercase hexadecimal, and a dependency name that is not a package name, or that differs from
the `name` of its package's manifest.

### Which files a package gives

The first of:

1. `modules` in the dependency;
2. `modules` in the package's `tlasm.json` at the commit;
3. every `*.tla` file directly in `modules/` at the commit whose name is a
   module's (F4), if it has that directory; others are skipped;
4. every such file directly in the root of the commit; others are skipped.

**[F7]** A package with no manifest is a package if one of 3 and 4 gives it a
file. A client must refuse a package that gives none, one that lists a path
the commit does not have as a regular file (a symbolic link, a directory and
a submodule are not), one that lists a path twice, and a project in which two
files have one name, or names that differ only in case. A client must refuse
two packages that give a module of the same name, and name both.

## Sources and versions

Two URLs are one source if they are equal after removing a trailing `/` and
`.git`, and writing `https://host/path`, `ssh://user@host/path` and
`user@host:path` all as `host/path`.

A package is a git repository. Its versions are tags, and a commit is
reached by its name.

### Versions and ranges

A tag is a **version tag** if it is one to three decimal numbers separated by
`.`, after an optional `v`. Missing numbers are 0, and versions compare
number by number. A tag that is not one (a
pre-release, `v2.0.0-rc1`) is reached only through `tag`. Of two tags with
one version, the one that starts with `v` is that version, and then the first
in byte order.

A range is one or more comparators separated by spaces, all of which must
hold: a version (exactly it), `>=V`, `<V`, `^V` (`>=V <` the next major, or
for `^0.Y.Z` the next minor). **[F8]** A range with no `^`, `>=` or exact
comparator has no lower bound, and a client must refuse it.

### Resolution

A project has at most one version of each package. **[F9]** A client makes the
set of packages so, and with no network apart from the fetches:

1. The requirements start as the root's `dependencies` and
   `devDependencies`.
2. Each requirement is taken to a commit, once: a range, to the commit of the
   lowest version tag of its repository that satisfies it; a tag, to the
   commit it points to (an annotated tag is peeled); a commit, to itself.
   The package's manifest at that commit, if it has one, adds its
   `dependencies` to the requirements, until each is taken. A dependency's
   `devDependencies` and lock are ignored.
3. For each name, over every requirement reached, including those of versions
   not selected: all name the same source; if any is a `tag` or a `commit`,
   all of those name one commit, which is selected, and it must carry some
   version tag that satisfies every range (a required `tag` need not be it); else the highest of the commits'
   versions is selected, and it satisfies each range.

A client must refuse, naming the culprit, what fails any of this: two
sources, two commits, no version tag that satisfies, a tag or a commit the
repository lacks, a manifest that cannot be read. The order of the
requirements and the day do not change the result.

## The lock: tlasm.lock

```json
{
  "tlasm": 1,
  "requires": {
    "seqs": {
      "git": "https://example.org/seqs",
      "version": "^1.0.0"
    }
  },
  "packages": {
    "seqs": {
      "git": "https://example.org/seqs",
      "commit": "0123456789abcdef0123456789abcdef01234567",
      "tag": "v1.0.0",
      "files": ["modules/A.tla","modules/B.tla"],
      "hash": "sha256:038895c4e99cbe51dda51b326dc7b0177d35e2f62b776b0f60601c9afa04a1f1"
    }
  }
}
```

- `requires` is a copy of the root's `dependencies` as they were when the
  lock was written, and `devRequires` of its `devDependencies`, left out when
  empty.
- `packages` has an entry for each selected package: `git`, the source as
  a requirement wrote it: the first, in the order of the resolution, that is
  a `tag` or a `commit`, else the first that has the selected version;
  `commit`, the full name; `tag`, if one was used: a requirement's `tag`
  (the first in byte order, if several name the commit), else, if a requirement
  of the package is a range, the selected version tag of the commit: of those
  that satisfy the ranges, the lowest version, and of tags of one version the
  one that starts with `v`, then the first in byte order; with no `tag`
  requirement and no range (every requirement a `commit`), no `tag`; `files`, the package's files (modules, then those of
  `files`) as paths in the repository; `hash`.

**[F10]** The order is fixed: `tlasm`, `requires`, `devRequires`, `packages`;
in a package `git`, `commit`, `tag`, `files`, `hash`. Members the client does not know follow the known ones, in their order. `files` are in
the byte order of their file names, without directories. Packages are in the order
their first requirement was reached: the manifest's `dependencies`, then its
`devDependencies`, then those of each requirement in turn.

**[F11]** A lock is **out of date** when its `requires` differs from the
manifest's `dependencies`, or its `devRequires` from the `devDependencies`, each
compared as a JSON object with the order of its keys not counting. A
client rewrites a lock only then. A tag that moved, or a release made since,
changes nothing until the manifest changes.

**[F12]** A lock is **broken** if a name in `requires` or `devRequires` has no
package, or a package lacks a field or has a bad one (`hash` is `sha256:` and 64
lowercase hexadecimal digits; `commit` is 40 or 64 of them; `tag` and
`version`, if present, are strings; `files` is a non-empty array of paths), or has a `git` that is
a `file://` URL while the manifest has no `file://` dependency to reach it
(a lock must not make a client read a local path the manifest does not name). A client must refuse it
on every command that reads it, and change nothing, and not take it as empty.

**[F13]** When it makes a lock, a client must refuse a tag that the old lock
had at another commit, from the same source: the tag moved. Deleting
`tlasm.lock` accepts the move.

### The package hash

**[F14]** The hash of a package is computed from its files at its commit, as
git holds them: each file's bytes are its blob's (`git cat-file blob
COMMIT:PATH`), not what a checkout writes or an archive holds. No attribute
in `.gitattributes` (`export-ignore`, `export-subst`, `eol`, `ident`,
`working-tree-encoding`) changes them, and none changes which files
the package has: the file list is the commit's, as above. The file mode is
not part of the hash, and a file is never a symbolic link. For each file, in
the byte order of the file names without their directories, write a line:
the SHA-256 of its bytes in lowercase hexadecimal, two spaces, the file name
without directories, and a newline (LF). The hash is `sha256:` and the
SHA-256, in lowercase hexadecimal, of those lines, bytes in that order and no
other. It is what `sha256sum A.tla B.tla | sha256sum` prints in a directory
holding them, so a client checks `tlasm_modules/` against it.

A client that reads a forge's archive instead of git must use it only where
no attribute of the commit could make it differ from git, and otherwise read
the commit with git, or fail. It cannot tell from the archive alone that the
commit has a `.gitattributes`, since one may `export-ignore` itself: it must
ask the host, or read with git. A `.gitattributes` that is a symbolic link is
not read. **[F15]** A client that reads archives must
refuse a `.tar.gz` that is not a whole gzip stream, or whose tar is not a
multiple of 512 bytes ending in at least two blocks of zeros, and not install
the files it got (it may use git instead). A directory name in a
repository's address with `#`, `?` or `%` is part of the name: a client must
not read it as a URL's fragment, query or escape.

## The directory: tlasm_modules/

`tlasm_modules/` holds every package's files side by side, each under its
file name: module `M` is `tlasm_modules/M.tla`. A checker reads its modules
from there, after the directory of the module that names them and the
library directories its user gives it.

**[F16]** After a successful sync it holds each of the lock's files with the
bytes its hash covers, and no other file that a lock or the record shows
tlasm put there. If every file is there with the lock's hash and there is no
other `.tla` file, a sync writes nothing and needs no network.

**[F17]** A client removes a file only if it can show that it put it there: the
old lock lists it and the files of its package in the directory still have
the lock's hash for that package, or the record
`tlasm_modules/.tlasm-installed` lists it, with the file's hash. A file that is not so shown stays, with a warning, a `.tla`
file included. A record that cannot be written is a warning, and the command
still succeeds; a record that cannot be read is no record.

The **record** is one JSON object in UTF-8, `{"tlasm": 1, "files": {NAME:
[PROOF, ...]}}`. NAME is a file's name in `tlasm_modules/`. A PROOF is the
SHA-256 of the file's bytes as 64 lowercase hexadecimal digits (no `sha256:`)
or, for a symbolic link, `link:` and its target. The record lists a file if
one of the name's proofs is that of what is there now. A record that is a
symbolic link, is not UTF-8 or not a single JSON value, whose `tlasm` is not
the number 1 or whose `files` is not an object is no record; inside an entry,
what is not a string proves nothing. A sync that installs writes the proof of
each file it installed, and keeps the entries of the files it keeps; an
up-to-date sync adds the proofs of the lock's files, those it has verified
against the lock's hashes.

**[F18]** A sync must refuse a `tlasm_modules` that is not a directory,
including a link to one, and one that holds a link other than a member's own.
A member's link is `../` and a path (F4) that stays inside the project; any
other link is refused, whatever it points to. A sync writes and removes nothing
through a link.

**[F19]** A command that fails changes nothing, up to its first rename into the
project (module files are renamed one at a time, so an I/O error part way can
leave some new and some old; it removes its temporary files): not `tlasm.json`, `tlasm.lock`,
`tlasm_modules/` or their contents, at an error or a failed write. A
client installs the files into the directory only after the new lock is
written or can be, restores what it replaced if a later step fails, and
leaves no temporary file for a later command to find.

**[F20]** A sync that changes a file's name only in case (`foo.tla` to
`Foo.tla`) leaves the new name there, on file systems that fold case too.

**[F21]** Two commands that run in one project at once must not lose a change.
A client that changes the project (`add`, `remove`, `lock`, `sync`) takes an
exclusive advisory lock on the project's directory, as `flock(fd, LOCK_EX)`
on that directory opened for reading: the directory of the `tlasm.json` it
found, or of a workspace's root. It takes the lock before it reads a manifest
or a lock, holds it until it exits, and, if another process holds it, waits
for it (and may say so). Where it cannot lock the directory (a network file
system), it warns and goes on. The lock is a property of the open directory,
adds no file to the project, and ends with the process, so a killed command
leaves none. A client that locks another way cannot exclude a client that uses
this one, so it must use this where the system has `flock`. A command that
only reads (`-test`, a checker) takes none.

## Commands

A conforming client has these, which are uv's `add`, `remove`, `lock` and
`sync`; the conformance suite runs a client through them (see its
`README.md`).

| command | does |
|---|---|
| `add [-dev] URL[@TAG]` | write the dependency into `tlasm.json`, then lock, then sync; see below |
| `remove NAME` | delete it, then lock, then sync |
| `lock [-locked]` | write `tlasm.lock` from `tlasm.json`; `-locked` fails if it is missing or out of date |
| `sync [-locked] [-frozen]` | lock, then make `tlasm_modules/` match the lock; `-locked` and `-frozen` fail if there is no lock; `-frozen` installs the lock without comparing it with the manifest, and fails on a broken lock |

**[F22]** `add` writes the dependency as follows, so that another client
locks what it does. Its name is the `name` of the package's manifest at the
chosen commit, else the last part of the URL without `.git`. With no `@TAG`
the chosen commit is the highest version tag's, else the head's. A version
tag, with or without `@`, is written `"version": "^X.Y.Z"` for three numbers
and `">=X.Y"` or `">=X"` for fewer, not as a `tag`; a tag of 40 or 64
hexadecimal digits is written as a `commit`; any other tag as a `tag`; with
no tag at all, the head as a `commit`. Adding a name again replaces it. `add` and `remove` write `dependencies`, an
empty object if need be, in a manifest that has none, before
`devDependencies`. If
there is no `tlasm.json` at or above the directory, `add` creates one,
`{"tlasm": 1}`, there.

**[F23]** A command exits 0 on success and non-zero on an error, which it
says on standard error.

## What a client does not do

It does not read `EXTENDS`, run a solver, keep a cache or a registry, or
trust a dependency's lock. It does not run a program a manifest or a package
names.
