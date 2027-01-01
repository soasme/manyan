# Backend registries

A registry is a place that lists builds of TLA⁺ model checkers, so that
`manyan -backend-install`, `-sync` for a project's pins
([tlasm.md](tlasm.md#backends)), and a `-backend` run that needs a build not yet
installed, can install them, and `-backend-list -all` can list them
([backends.md](backends.md)). The default
is [soasme/tlaplus-mc-standalone](https://github.com/soasme/tlaplus-mc-standalone).
Anyone can serve another: a GitHub repository's releases, or files on a web
server. This page is the contract. A registry that follows it works with every
client that does. `specs/backend-registry/` models the rules marked **(model)**.

## What a registry serves

A registry is a **base URL** ending in `/`. It serves one required file,
`BASE` + `registry.json`, and the files that file names. Nothing else is read.
`index.json` and `versions.json` of tlaplus-mc-standalone are older views of the
same facts; a registry need not serve them and a client never needs them.

```json
{
  "format": 1,
  "latest": {"tlc": "1.8.0-pre+26dcc43"},
  "artifacts": [
    {
      "checker": "tlc",
      "version": "1.8.0-pre+26dcc43",
      "target": "linux-x86_64",
      "url": "tlc-1.8.0-linux-x86_64.tar.gz",
      "sha256": "2af63bcd751553fe37f123d4508099a1e827feb572e9aa5fbccbf508e309d50a",
      "format": "tar.gz",
      "path": "tlc/bin/tlc",
      "run": ["-config", "{config}", "{module}"],
      "requires": [],
      "commit": "305edcd80f1b82528af6d5912157eabe9552e1b2"
    }
  ]
}
```

| member | |
|---|---|
| `format` (top level) | integer, `1` today |
| `artifacts` | the builds, a list |
| `latest` | optional: checker id to the version a bare name gets |
| `skipped` | optional: versions that are not published, a list of `{"checker", "version", "reason"}`, all non-empty strings. Per version, not per target; a version is never also in `artifacts`. Asked for one, a client exits non-zero printing `NAME VERSION is not available: REASON`, and prints the reason as one line of text with its control characters replaced. A version in neither list is unknown |
| `checker` | the checker's id, such as `tlc`, `apalache` |
| `version` | a string, as the checker's maker writes it. Versions do not sort, and two may name the same bytes (`1.8.0` and `1.8.0-pre+26dcc43`) |
| `target` | `linux-x86_64`, `linux-arm64`, `macos-arm64` or `macos-x86_64` |
| `url` | where the file is. Absolute, or relative to the URL `registry.json` was read from, so a directory can be copied to another server |
| `sha256` | 64 lowercase hexadecimal digits |
| `format` (artifact) | `tar.gz`; `binary`, when the file is the program; or `file`, when it is a file the program needs, such as a `.jar` ([below](#upstream-files)) |
| `path` | the program inside the archive, as a path from the archive's root; empty for `binary` and `file`. A client assumes no top directory |
| `run` | the checker's arguments, with `{module}`, `{config}`, `{tmp}` and, for `file`, `{file}` in them. For `file` it is the whole command, program first |
| `requires` | optional: programs the checker needs on the user's `PATH` and the registry does not provide, such as `java` or `node>=22` ([below](#upstream-files)) |
| `glibc` | optional, Linux targets: the lowest glibc the binary runs on, as `"2.39"` |
| `commit` | the source commit, when known |
| `violation_exit_code` | optional: `0` on a build that exits 0 even where it finds a violation, as TLC 1.5.6 and 1.5.7 do. A client says to read its output. Absent from every other build |

A client ignores members it does not know, at every level. It skips an entry
whose `format` or `target` it does not know, or whose `target` is another system,
and never refuses the registry for one: a registry can add a kind of entry later
and clients built to this page go on. (A `format` of the file as a whole is
different: [see below](#format-version).) Clients that predate this section may require an archive to hold
`NAME/bin/NAME`; a client that follows this page does not.

## Upstream files

An entry may point straight at a file the checker's own project publishes: an
absolute `url` and its `sha256`, nothing copied. For an archive that is `tar.gz`
or `binary`. For a file that is no program, such as TLC's `tla2tools.jar`, the
`format` is `file`: the client stores it as downloaded, under its own name, and
`run` is the whole command, with `{file}` for the stored path:

```json
{"checker": "tlc", "version": "1.8.0", "target": "any", "format": "file",
 "url": "https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar",
 "sha256": "…", "path": "", "requires": ["java"],
 "run": ["java", "-cp", "{file}", "tlc2.TLC", "-config", "{config}", "{module}"]}
```

`target` may be `any` for a file that runs wherever its `requires` do; a
client takes an entry of its own target before one of `any`.

`glibc` is for a Linux binary built against a newer glibc than an old system has,
which a registry may point to as upstream built it. A client reads the system's
glibc before it downloads; if that is lower than the entry's `glibc`, or the
system's C library is not glibc, it takes another entry of the same version and
target that it can run, and with none refuses, installing nothing:
`tlc-rs 0.4.0 needs glibc 2.39; this system has 2.35`. An entry with no `glibc`
makes no claim. The field is not read on macOS.

`requires` names programs the registry does not provide. A client looks for each
on the `PATH` before it downloads, and if one is missing refuses with the
checker, the program, and nothing installed: `tlc 1.8.0 needs java, which is not
on the PATH`.

An element is a program's name, or `NAME>=VERSION`, the version being numbers
with dots between and no spaces. For that the client also runs
`NAME --version` before it downloads and compares the first version number it
prints; an older one, or none, is refused the same way: `tla-ts 0.0.36 needs
node >= 22, found 18.19.1`. A client refuses an element it cannot read. The
registry's own archives that carry their runtime, as TLC's and
Apalache's of tlaplus-mc-standalone do, list nothing.

## Layouts

Both serve `registry.json` at the base, and nothing else differs.

| | base |
|---|---|
| GitHub release | `https://github.com/OWNER/REPO/releases/latest/download/` (the newest release), or `.../releases/download/TAG/` (one release) |
| static site | any `https` URL ending in `/`, such as `https://example.org/registry/`; or an `http` one, without credentials, since `sha256` still checks every download |

A GitHub release sends asset downloads on to another host
(`objects.githubusercontent.com`); a client follows that, to `https` only, and
sends no credentials there ([below](#user-and-password)). `file://` serves a
registry for tests, and is never a default.

## Format version

A client reads the `format` of `registry.json` first. A number above the highest
it knows is refused, with the registry's base, the number, and the highest the
client reads; nothing is installed from that registry. A missing `format`, one
that is not an integer, or one below 1 is refused too. A change that old
clients can ignore keeps the number; one they cannot raises it.

## Builds, versions, and the pin

* **It only grows.** A build, once listed (`checker`, `version`, `target`,
  `sha256`), is never changed or removed, and its `url` should keep serving the same
  bytes (a publisher cannot promise it for another project's file, or for a
  release it withdraws). A client that cannot fetch an entry, or gets bytes
  with another digest, says so and tries another entry with the same `sha256`;
  with none left it fails, naming the entry. A rebuilt version is
  a new entry. The order of entries may change.
* **The last entry is the one the publisher recommends.** Of the entries of
  one `checker`, `version` and `target`, the last is taken when nothing else
  decides.
* **A bare name** (`-backend tlc`) gets the version in `latest`. With no `latest`
  for it, it gets the one version the registry lists for that checker; where there
  are several, the client refuses, lists them, and asks for `NAME@VERSION` or a pin.
  One exception, for now: the **default** registry with no `latest` member at
  all is read as Manyan 0.38 read it. A bare name is the version of its
  `index.json`, and of one version's builds the index's comes first, then
  tlaplus-mc-standalone's own before an upstream's. Once it serves `latest`,
  and in any registry you name, the rules above are the whole of it: the last
  listed build wins, and `index.json` and `versions.json` are never read.
* **A pin is a digest**: the `sha256` of the file `url` serves, which is the
  archive's own bytes, or the program's for `binary`, and not of anything
  unpacked. A pin picks its build by that digest: an entry with that `sha256` for
  this target, in any registry, is the build. So a pin means the same build in
  every registry, and a registry cannot change what a pin gives. **(model:
  `Verified`)**
* **The lock** (`tlasm.lock`) records the base URL of the registry each pin came
  from. A pinned install looks there first, and goes to the others, in order,
  only when that registry has no entry with the digest, is unreachable, or serves
  other bytes.
  **(model: `LockFirst`)**
* **The bytes are the listed bytes.** An install compares the file's SHA-256
  with the entry's, and installs nothing on a difference. **(model: `Listed`)**
* **Archive layout** is as in [backends.md](backends.md#what-is-checked), and
  asks only this: no entry has a `..` component or an absolute name, an entry is
  a file, a directory, or a link that stays inside, and `path` names a file. An
  archive may hold one file at its root, or a program beside its licence files.

## Which registry

`tlasm.json` names registries in order, and the first that lists the checker wins:

```json
{"tlasm": 1, "registries": ["https://example.org/registry/"]}
```

`registry` is the same with one base. With neither, the default registry. The
environment variable `MANYAN_BACKENDS_REGISTRY` and the flag `-backend-registry
URL` replace the project's list for one run; they take URLs with a comma
between. A build already installed runs with no network, whichever registry it came from
([backends.md](backends.md#which-version-runs)); `-backend-install` asks the
registries again. A pin is made only of a build that one of them lists. For an
unpinned install:

* the registry is the first in the order that lists the checker. One that is
  unreachable is not passed over: the install stops and says which, since a
  later registry may list another build under the same name. **(model:
  `FirstWins`)**
* a pinned install may be served by any registry in the list that has an entry
  with the digest and serves those bytes: the lock's registry first, if it is in
  the list, then the others in order. One that serves other bytes is passed over,
  as an unreachable one is. With an override, only its registries are used, the
  lock's included: a mirror is not bypassed.

## User and password

For a private registry, HTTP Basic.

* Credentials are never in `tlasm.json` or `tlasm.lock`. They come from the
  environment variable `MANYAN_BACKENDS_AUTH_<NAME>` (`user:password`; `NAME` is
  the base URL's host, and port if it has one, in upper case, with `.`, `-` and
  `:` as `_`), or else from `~/.netrc`, or else from
  `$XDG_CONFIG_HOME/manyan/backends-auth` (`~/.config/manyan/backends-auth` when
  that is unset), which has netrc's syntax (`machine HOST login USER password
  PASSWORD`). The last is refused, by its path, if anyone but its owner can read
  it: `chmod 600`, as for an ssh key.
* They go to the registry's own host only, and only over `https`: not to the host
  a redirect names, and not to a host in an artifact's `url` that is not the
  registry's. **(model: `CredsHome`)**
* With `http://` and credentials the command is refused, and says to use
  `https://`, unless `-backend-insecure` is given.
* A URL with a user name or password in it is refused.
* They are never printed: not in an error, not in `-v` output, not in a trace,
  and not in a URL.

## What the model does not say

The model has no bytes, files or JSON. It checks the choices above: which
registry answers, what an install may take, where a credential may go. That a
credential is not printed, and the file format, are for tests. Mutants of each
rule are in `specs/backend-registry/`, as configs marked
`\* expect: NAME violated`.

## Conformance

`tests/backend-registry-conformance/run.sh BASE` (with the code, next to
`tests/tlasm-conformance`) checks a registry against this page: `registry.json`
parses and has a known `format`; each entry has its members and a `sha256` of
64 lowercase hex; each `url` serves bytes with that digest, for every entry or, with a sample
or a base given, for a sample or the entries added since; an archive's layout is safe. It passes on tlaplus-mc-standalone and on the test registry.
