# Other checkers: manyan -backend

Manyan can run other TLA+ model checkers. A project that depends only on
Manyan can still check a spec with TLC, Apalache or a Rust checker, with the
options it already gives Manyan.

Manyan does not contain these checkers. It downloads them from
[soasme/tlaplus-mc-standalone](https://github.com/soasme/tlaplus-mc-standalone),
which builds each one from its upstream source every week and publishes the
archives with an `index.json` (see its
[release format](https://github.com/soasme/tlaplus-mc-standalone/blob/main/docs/distributions.md)).
The design follows rustup and uv: install a version, pin it per project, keep
it in a cache.

This is new in 0.36.0 and its commands can change. It needs `curl` and `tar`
on the path, and a system with `fork`, so there is no Windows or WebAssembly
build of it. The archives exist for `linux-x86_64`, `linux-arm64`,
`macos-arm64` and `macos-x86_64`.

## Use

```sh
manyan -backend tlc Spec.tla          # installs the latest TLC on first use
manyan -backend tlc@1.8.0 -workers 4 -config Spec.cfg Spec
manyan -backend apalache -length 8 -inv Inv Spec
```

`-backend NAME[@VERSION]` is the first argument. The rest is a Manyan command
line, and the last argument is the module. Manyan translates the options (see
[Options](#options)), runs the checker in the current directory, prints its
output as it comes, and exits with its status, as Manyan's own
([Exit statuses](#exit-statuses)). It prints one line of its own on standard
error first, `manyan: running tlc 1.8.0`.

TLC 1.5.6 and 1.5.7 exit 0 even where they find a violation, and the status
passed on is theirs. Installing, running or pinning a build whose entry says so
(`violation_exit_code`) prints `manyan: tlc 1.5.7 exits 0 even on a violation:
read the verdict from its output`.

| command | does |
|---|---|
| `-backend-list` | list the installed checkers |
| `-backend-list -all` | list every version ever released that has a build for this system, newest first within a checker, and which are installed; from `registry.json`, else `versions.json`; without either, the latest release's, with a note |
| `-backend-install NAME[@VERSION]` | install a checker; without a version, the index's |
| `-backend-remove NAME[@VERSION]` | delete a version, or every version of the checker |
| `-backend-pin NAME[@VERSION]` | write the version into the project's `tlasm.json` |

```
$ manyan -backend-install tlc-rs
manyan: installing tlc-rs 0.4.0 for macos-arm64
tlc-rs 0.4.0: /Users/me/Library/Application Support/manyan/backends/tlc-rs/0.4.0-macos-arm64
$ manyan -backend-list
tlc-rs 0.4.0 macos-arm64 release 20261223
$ manyan -backend tlc-rs Bad; echo $?
...
12
```

The checkers are the ids of the index: `tlc`, `apalache`, `tlc-rs`,
`bbcvc-tla-rs`, and about twenty more
([list](https://github.com/soasme/tlaplus-mc-standalone/blob/main/docs/checkers.md)).

## Which version runs

The first that applies:

1. the `@VERSION` on the command line;
2. the project's pin;
3. the installed version of the latest release;
4. the index's version, installed first.

A version that is installed runs with no network. A version that is not is
installed from the latest index, else from the registry (see
[the registry](#the-registry)). The index holds one version of each checker
per release, and a new release is made every week, so a version leaves the
latest index. The pin therefore records the release that had it, and a version
the latest index lacks is read from that release's index (see
[the pin](#the-pin)). With no release recorded, Manyan looks the version up in
`versions.json`, which the latest release publishes beside its index and which
lists every version ever released
([tlaplus-mc-standalone#27](https://github.com/soasme/tlaplus-mc-standalone/issues/27):
until a release has it, such a version is refused). A version found nowhere is
refused with the versions the latest index has and the command that pins one.

### The registry

`registry.json`, beside the latest index, lists every build of every checker
with its SHA-256: an asset of a release of ours, or an upstream's own release
file. A version the latest index lacks is taken from it: the last build of ours
that is listed, else the last upstream one, which may lack the licenses and the
runtime that our archives bundle. A pin's SHA-256 picks any build. A version the
latest index has is taken from the index, unless the pin names another hash.

An upstream build installs the program its entry names, from a `tar.gz` or as
the bare file, and keeps its arguments in `installed.json`. Its release is
recorded as `upstream`.

Where `registry.json` cannot be had, `versions.json` and the release's index are
read instead, as above.

### Other registries

A project can name its own registries, private ones too, in `tlasm.json`
(`"registries": [...]`), and a run can override them with
`MANYAN_BACKENDS_REGISTRY` or `-backend-registry URL`.
[backend-registry.md](backend-registry.md) says which one answers, what a
registry serves, and where a password comes from. With registries named,
`MANYAN_BACKENDS_INDEX` and `MANYAN_BACKENDS_RELEASES` are not used.

```sh
manyan -backend tlc Spec -backend-registry https://example.org/registry/
```

### The pin

`-backend-pin tlc@1.8.0` writes this into the `tlasm.json` of the current
project, and makes one if there is none, as `-add` does:

```json
{
  "tlasm": 1,
  "backends": {
    "tlc": {
      "version": "1.8.0",
      "release": "20261223",
      "sha256": {"linux-arm64": "...", "linux-x86_64": "...", "macos-arm64": "..."}
    }
  }
}
```

A bare `-backend-pin NAME` takes the version of the latest index, whatever is
installed or pinned; where the index cannot be read, the newest installed one.

`-backend-pin` installs the checker if it is not installed, and writes the
release it was installed from and the SHA-256 of its archive for every system
that release's index lists, so a pin made on a Mac protects a Linux CI runner.
Pinning again from the same release fills in what is missing and never changes a
hash the pin has: if the release's index disagrees with one, `tlasm.json` is left
as it was. A pin from another release's archive is replaced whole. Where
the index cannot be read, only this system's hash is written, and Manyan says
so. A run or install whose archive has another hash than the pin's is refused,
so a re-uploaded asset or a changed index entry is noticed.

A version alone, `"tlc": "1.8.0"`, written by hand, is also a pin. A run by a
pin with no release, or no hash for this system, goes on and prints one warning
with the command that completes it. A system with no hash is not checked. Only
`-backend-pin` writes `tlasm.json`.

A `-backend` run finds the project from the module's directory upward, so
`manyan -backend tlc spec/Spec` uses the pin from anywhere under the project.
Other `tlasm.json` fields stay, and `-add` keeps the key ([tlasm.md](tlasm.md)).
`tlasm.json` holds the hash the pin asks for. `-backend-pin` also records in
`tlasm.lock`, under `backends`, the pin and the registry the build came from, and
a pinned install looks there first ([backend-registry.md](backend-registry.md));
`-lock` and `-sync` write the key from `tlasm.json`'s pins, and `-sync` installs
them ([tlasm.md](tlasm.md#backends)). Releases before 0.39.0 ignore it, and one that
rewrites a stale lock drops it: after such a rewrite, pin again with 0.39.0 or
later. A project that has dependencies and no lock yet gets none from a pin,
which says so: run `manyan -lock`, then `manyan -backend-pin NAME@VERSION`.

## What is checked

The index lists the SHA-256 of every archive. An install:

1. downloads the archive into a scratch directory inside the cache;
2. compares its SHA-256 with the index's, and stops on a difference;
3. lists the archive, and stops if any entry is outside the checker's own
   directory, or has a `..` component;
4. unpacks it, and stops if it holds anything but directories, files and
   links that lead to somewhere inside; checks that the program, `NAME/bin/NAME`
   in the index's archives and the entry's `path` in a registry's, exists
   and can run;
5. writes `installed.json` (checker, version, target, release, sha256), and
   only then renames the directory into place.

A directory without `installed.json` is not an install and is never run. A
failed or interrupted install leaves nothing under a checker's name, and
two installs of the same version at once keep the first. Only
`https://` URLs are fetched, with redirects to `https://` only. `file://` is
allowed only when the index itself was read from a `file://` URL, which is how
the tests work.

What this does not give you: the hash comes from the same release as the
archive, so it guards against a bad download, not against a release that was
published bad. Without a pin, or for a system a pin has no hash for, an
archive uploaded again with its index goes unnoticed. Nothing checks an install again once it is made. Archives are not signed. A checker runs with your
privileges, as any program you download does.

## Where things are

| | |
|---|---|
| `$MANYAN_HOME/backends` | if `MANYAN_HOME` is set |
| `$XDG_DATA_HOME/manyan/backends` | else, if `XDG_DATA_HOME` is set |
| `~/Library/Application Support/manyan/backends` | else, on macOS |
| `~/.local/share/manyan/backends` | else |

Under it, a checker's versions are `NAME/VERSION-TARGET/`. Delete a directory,
or use `-backend-remove`. `MANYAN_BACKENDS_INDEX` is the URL of the latest
index, `https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json`
by default, and the index of release R is `$MANYAN_BACKENDS_RELEASES/R/index.json`,
the same site's `releases/download` by default. Scratch directories are made
in `TMPDIR` and in the cache, and removed when the command ends, or a SIGTERM, SIGINT or SIGHUP ends it.

## Options

A checker has its own command line. Manyan maps what it can and refuses the
rest: it prints which option has no counterpart, exits 255, and runs nothing.
To give a checker an option Manyan has no name for, write it after `--`, before
the module. Those arguments go to the checker as written, in front of the
module and after the ones Manyan translated:

```sh
manyan -backend apalache -length 5 -- --smt-solver=cvc5 Spec
```

### TLC, tlc-rs and bbcvc-tla-rs

These three take TLC's command line, and Manyan's options are TLC's. Every
option goes through as written, except:

- `-noTE` and `-noTEBin` are Manyan's names for `-noGenerateSpecTE` and
  `-noGenerateSpecTEBin`;
- `-metadir` is a scratch directory if you gave none, so the run leaves no
  `states/` in the current directory;
- `-Dk=v` is refused: TLC takes it before its class name, not after. Set
  `JAVA_TOOL_OPTIONS=-Dk=v` for a Java checker;
- `-length` and `-run-dir` mean what they mean to Manyan (see
  [below](#options-that-depend-on-the-checker)), and are not passed on;
- these are Manyan's own and refused: `-coordinator`, `-join`, `-jit`,
  `-symbolic`, `-cinit`, `-max-error`, `-typecheck`,
  `-lint`, `-fmt`, `-allow-io`, `-vacuity`, `-strict`, `-minimize`,
  `-stack`, `-integers`, `-validateTrace`, `-mcp`, `-result`, `-timeout`,
  `-memory`.

`-backend tlc` also puts on TLC's class path, in name order, the `.jar`
files of the project's `tlasm_modules/` ([tlasm.md](tlasm.md)) that come
from packages its `dependencies` or `devDependencies` name, so a package
two steps away adds no Java code unseen. The jars must be as `tlasm.lock`
pins them. They run with your privileges. With jars to add, Manyan starts
the archive's Java itself, with the flags its `tlc` script gives.

Jars go to TLC alone. For the modules of `tlasm_modules/`, see
[Installed modules](#installed-modules).

An option TLC has that Manyan does not is passed on, and the checker answers
for it. A checker may refuse an option that TLC takes: tlc-rs
and bbcvc-tla-rs run a part of TLC's, and say so.

#### Options that depend on the checker

| Manyan | TLC, tlc-rs, bbcvc-tla-rs | Apalache | any other checker |
|---|---|---|---|
| `-length N` | explore behaviors of at most N steps, a violation only within them: an action constraint on `TLCGet("level")`, in a module Manyan generates; the summary says the search was bounded | `--length=N`: a bounded symbolic search (10 if you give none) | refused |
| `-run-dir DIR` | write the counterexample to `DIR` as ITF, translated from the text the checker prints | `--run-dir=DIR`: Apalache's own ITF, as it wrote it | refused |

With `-length N`, Manyan gives the checker a module of its own, `ManyanLength`,
that extends the spec (`EXTENDS Spec, TLC`) and defines `ManyanSteps ==
TLCGet("level") < N`; the configuration, `-config`'s or `SPEC.cfg`, is copied
with `ACTION_CONSTRAINT ManyanSteps` added, and the checker is run on the
module and the copy. The module, the copy and links to the spec's own
modules and the project's `tlasm_modules/` are in a scratch directory that is
removed when Manyan ends, so the files the checker writes beside the spec
(`Spec_TTrace_*.tla`) go there too, and the project is not written. No checker
is changed. TLC checks the state a step the constraint refuses reaches and does
not go on from it, so behaviors of N steps are checked, and a state N steps
from an initial one is not expanded: a deadlock there is not reported.
`-length 0` is refused, with nothing run: the initial states' steps would be
checked. The checker's line `Model checking completed. No error has been
found.` is given as `... No error has been found in the bounded search:
behaviors of up to N steps.`, so that no pass is read as unbounded. It does not
change the status. A violation within N steps is the checker's, as it prints it.
The bound is the checker's own `TLCGet("level")`, which Manyan does not
check; `tests/backends.py --net` runs it on TLC, tlc-rs and bbcvc-tla-rs, on a
counter that violates at step 5: `-length 3` and `4` pass, `5` finds it.

With `-run-dir DIR`, Manyan reads the first counterexample in the checker's
output, as TLC prints it, and writes `violation1.itf.json` and
`violation.itf.json` to `DIR`, or `violation0.itf.json` for a deadlock, as
`-run-dir` of Manyan's own search does ([manual.md](manual.md#counterexamples-in-itf)):
the same states for the same model as Manyan's own search writes, but for the
constants, which the text does not have. The text has no types, so each value is read by its shape: a
record `[a |-> 1]` is an object, `(k :> v @@ ...)` a `#map`, `{...}` a `#set`,
`<<...>>` a list, an integer a `#bigint`, and a name a string; the
variables are in the order the checker printed them. A lasso's `Back to state
K` is `"loop": K - 1`, and `Stuttering` is a loop to the last state. The
checker's output, its status and its own files are unchanged. A counterexample
that Manyan cannot read (a value it does not know, a state with other
variables than the first) is not written, and standard error
says why: `manyan: the counterexample is not written to DIR: the text of tlc
has a value it does not know`. Apalache writes its ITF to `DIR` itself, and
Manyan does not touch it. `-run-dir` is from where `manyan` is run, also for
a spec in another directory.

### Apalache

Apalache checks symbolically, as `manyan -symbolic` does, and takes these:

| Manyan | Apalache |
|---|---|
| `-config FILE` | `--config=FILE`; `SPEC.cfg`, if it exists, when you give none, as Manyan |
| `-deadlock` | `--no-deadlock` |
| `-length N` | `--length=N` |
| `-inv NAMES` | `--inv=NAMES`: operator names, as `Inv` or `InvA,InvB`; Manyan's `-inv` also takes an expression, which Apalache cannot |
| `-cinit NAME` | `--cinit=NAME` |
| `-max-error N` | `--max-error=N` |
| `-run-dir DIR` | `--run-dir=DIR`: Apalache writes its ITF there, and Manyan leaves it |
| `-symbolic` | nothing: it is always symbolic |

Anything else is refused, `-workers` and `-metadir` among them. The module
gets `.tla` added, as Apalache wants a file name.

### Any other checker

The `checker.json` of each archive has the arguments that check a spec, as
`"run": ["check", "--config={config}", "{module}"]`. For a checker Manyan has
no table for, Manyan runs those, with the module and `-config` (or `SPEC.cfg`,
if it exists; else the config's argument is left out, with the flag before it),
and refuses every other option.
The module is `SPEC.tla` if that file exists, so `Spec` and `Spec.tla` check
the same file; else it goes as written.
A `run` with no `{module}` is refused, as is `-config` when it has no
`{config}`: nothing is run, so nothing passes unchecked.
This is untested for most of the index: whether it runs depends on the
checker, and its statuses may not mean what Manyan's do.

`stla` is one that was tried: sTLA+ 1.0.0, a port of TLC to Blood, with a
`linux-x86_64` archive only. `manyan -backend stla -config Spec.cfg Spec`
exits 0 on a passing spec and 12 on an invariant violation, as TLC, and
`-workers` is refused.

## Signals

SIGTERM or SIGHUP sent to Manyan is passed on to the checker, which is killed if
it has not ended in 10 seconds.

## Installed modules

In a project with a `tlasm_modules/` ([tlasm.md](tlasm.md)), `-backend` has
the checker search it, in the way the checker's source, README or `--help`
gives. Manyan reads it itself.

| checker | how Manyan gives it `tlasm_modules/` |
|---|---|
| TLC | `-DTLA-Library=`, unless `JAVA_TOOL_OPTIONS` gives a `TLA-Library` |
| stla, tlc-static | `-DTLA-Library=` before `tlc`, or first, unless `JAVA_TOOL_OPTIONS` gives a `TLA-Library` |
| everystate, tla-ts | `-DTLA-Library=`, unless `JAVA_TOOL_OPTIONS` gives a `TLA-Library` |
| tlac, tlc-rs | the variable `TLA_LIBRARY`, unless you set it |
| tlaplusplus | the variable `TLA_LIBRARY_PATH`, unless you set it |
| irontla | `-TLA-Library DIR` |
| bbcvc-tla-rs, diodor | `--library DIR` |
| dive | `--library-path DIR` |
| taehoon-tla-rs, warpspec | `--lib DIR` |
| tla-lean, tlago, tlx | `-I DIR` |
| tla-mc | `-lib DIR` |
| Apalache, moon-tla, tla-rs | links, as below |

A spec that names `Apalache` or `Variants`, which Manyan has built in
([manual.md](manual.md)) and a checker has not, gets the checker a scratch
directory in `$TMPDIR` in place of `tlasm_modules/`: a link to each module of
`tlasm_modules/`, and the text of each of the two that it has none of. A file of
either name in the spec's directory is the checker's first, so none is written.
TLC, stla, tlac, tlc-static and the others of the table take it as they take
`tlasm_modules/`. Apalache has both of its own; moon-tla and tla-rs, which look
in the spec's directory only, are not given them, and Manyan says so on
standard error. An upstream's build of TLC takes no
library, so with such a spec Manyan stops, as it does for `tlasm_modules/`.
Manyan writes nothing in your project.

TLC, stla, tlac and tlc-static search `tlasm_modules/` only for a module named
without a directory. For a spec named with one, as `manyan -backend tlc
proj/Spec`, Manyan runs the checker in `proj/` and names the module `Spec`. A
path you give (`-config`, `-metadir`, `-userFile`, `-recover`, `-dump`) is made
absolute first, so it means what it meant where you are. What follows `--` is
the checker's, as written, and is read from `proj/`. Files the checker writes
in its working directory, such as TLC's `Spec_TTrace_*.tla`, are now beside the
spec.

Apalache, moon-tla and tla-rs look for a module in the spec's directory and
nowhere else. When `tlasm_modules/` has a module, Manyan makes a scratch
directory in `$TMPDIR` with a link to each `.tla` and `.cfg` file of the spec's
directory and to each module of `tlasm_modules/` that the spec's directory has
no file of, and gives the checker the spec in it. The links are removed when
Manyan ends, and Manyan writes nothing in your project. The checker's working
directory is unchanged, so Apalache's `_apalache-out/` is where it was. The
checker's own messages name the scratch directory, not the project. Apalache
replaces `FiniteSetsExt` and `SequencesExt`, among others, with its own
(`StandardLibrary.scala:90`), so a link does not change those.

The table follows each checker's current version. An older build may refuse
the option, and then says so.

For any other checker (aemiformal, fasttlc, statehound and any new one), no
way is known: Manyan says on standard error that the modules are not visible to
it (Apalache and Variants too, for a spec that names one), and runs it. The sources were read at the commit of the registry's build,
and each way was run on a spec whose module only `tlasm_modules/` has.

| checker | what its source does | where |
|---|---|---|
| tlc-rs 0.9.1 | takes a path list in `TLA_LIBRARY`; also `-I`, `--lib` and `-DTLA-Library=` | `tla-cli/src/options/library.rs:3-15` and `:22-52`, read at `tla-cli/src/options.rs:326` |
| Apalache 0.63.0 | no variable, option or JVM property: SANY looks in the working directory, the spec's directory, then its own library; `-DTLA-Library` in `JVM_ARGS` did not find `React` | `tla-parser/src/main/scala/at/forsyte/apalache/tla/imp/SanyImporter.scala:111-141`, `SanyNameToStream.scala:32`, `docs/src/apalache/running.md:283-295` |
| tla-rs 0.24.12 | the directory of the importing module only; `add_search_path` has no caller outside tests | `src/modules.rs:106-122`, `:57`, `:1092` |
| moon-tla 20261228 | the spec's directory only | `cmd/main/main.mbt:101` and `:110` |
| tlaplusplus 1.2.34 | takes a path list in `TLA_LIBRARY_PATH`, after the importing module's directory | `src/tla/module.rs:151-155` and `:168-190` |
| irontla 1.6.2 | `-TLA-Library DIR`, or `TLA_LIBRARY`, after the spec's directory | `src/main.ll:469-470`, `:1538`, `:2751`; `research/cli_spec.md:187` |
| tla-ts 0.0.37 | `-DTLA-Library=` before the main class, also for a spec named with a directory | `packages/tla-ts/src/cli/java-launch.ts:7` and `:23-24`, `packages/tla-ts/src/cli/tlc.ts:375-380` |
| tlc-static 2026.12.24 | TLC's `-DTLA-Library=`, which a native build takes, and for a module named without a directory only; the TLC is built from tlaplus at the `TLA_REV` of the Dockerfile (found by running it) | `Dockerfile:7`, `README.md:40-41` |
| aemiformal 1.2.0 | no way: the `EXTENDS` list is parsed and dropped, so no module is read, from any directory | `Sources/TLACore/TLAParser.swift:62-64` |
| fasttlc 0.7.0 | `-DTLA-Library=` only in its `java` emulation (`fasttlc java ...`), which Manyan does not run; its own mode is given no library | `src/main.rs:13` and `:30`, `src/cli.rs:1865-1867` |
| statehound 0.4.2 | `-I DIR` is read and passed to its engine, which exits 1 with "more than one input files" (found by running it) | `crates/statehound/src/args.rs:73`, `crates/statehound/src/main.rs:193-197` |

## Exit statuses

Manyan returns the checker's status when it is one of Manyan's: 0, 1, 10 to 14,
75 to 77, 150, 151 and 255 ([the list](manual.md#exit-statuses)). Any other
status, and a signal, is 255, and Manyan prints which status the checker gave.
Manyan never turns a status into 0. These checkers use Manyan's statuses:

| checker | notes |
|---|---|
| TLC | the same statuses, by definition |
| tlc-rs, bbcvc-tla-rs | 0, 11 and 12 as TLC, as checked; tlc-rs also exits 2 (refused the request), 3 (a defect) and 4 (a limit), which become 255 |
| Apalache | 0 is no error, 255 an error. It exits 12 for a deadlock as for a violated invariant; Manyan reads `The outcome is: Deadlock` in its output and exits 11 for that. Other violations stay 12 |

## Gaps

- **Output** is the checker's. Manyan adds one line on standard error and
  changes nothing else, so `-tool` and `-userFile` act as the checker does
  them. Manyan's `-result FILE` is refused.
- **Apalache is bounded.** It looks for a violation within `-length` steps
  (10 if you give none). Status 0 means none was found in that many steps,
  not that there is none. With `-length`, a TLC-family checker is bounded
  too, and says so (see [Options that depend on the checker](#options-that-depend-on-the-checker)). It also needs type annotations, which TLC and
  Manyan do not; a spec without them gives 255 there, where `-typecheck` in
  Manyan gives 120. It writes `_apalache-out/` in the current directory.
- **Limits.** `-timeout` and `-memory` are refused; wrap the run in
  `timeout(1)` or give the Java checkers `JAVA_TOOL_OPTIONS=-Xmx2g`.
- **Same name, different checks.** A checker named for TLC is not TLC: tlc-rs
  and bbcvc-tla-rs implement a part of it, and a spec may pass in one and fail
  in another.
- **Names.** `-backend` must be the first argument. A checker's id is the
  name of the archive, so `tla-rs` is the Rust checker of fabracht, and
  `tlc-rs` is another.
- **Targets.** There are no Windows builds, and the macOS binaries are not
  signed; a download by `curl`, as here, is not quarantined.
- **Java.** The archives of TLC and Apalache carry their own Java runtime
  (50 MB and 240 MB), so the machine needs none, and the checker does not
  use the one it has.
- **No build for a system.** A checker the release has no archive of for
  this system is refused with the ones it has
  (`no irontla for macos-x86_64 in release 20261223; it has: ...`).

## Tests

`make test-backends` checks named registries with
`tests/backend_registry.py`, over local `https` and `http` servers, and the
default one against a fake index of fake checkers over `file://`: the arguments each checker gets, the statuses, a wrong hash, an
archive that unpacks outside its directory, an install with no marker, the
pin, and that `-add` keeps it. `make test-backends-net` also runs the real
release's TLC, Apalache, tlc-rs and bbcvc-tla-rs on a passing, a failing and a
deadlocking spec, and checks each exits 0, 12 and 11; the gates workflow runs
it on Linux and macOS.
