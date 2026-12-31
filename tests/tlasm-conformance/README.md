# tlasm conformance

Cases that a `tlasm` client passes to read and write the same projects as
Manyan's. Each [requirement](../../docs/tlasm-format.md) `[F1]`…`[F23]` of the
format has cases here; a client that passes them all has the format.

```
tests/tlasm-conformance/run.sh CLIENT [CASE...]
```

needs `bash`, `git`, `sed`, `cmp` and `cksum`, and `python3` for the case that holds a lock; no network. It prints `pass`,
`FAIL` or `known` for each case, and exits 1 if any case fails.

## The client

`CLIENT` is a program that the runner calls in a project's directory with a
command, as the [format](../../docs/tlasm-format.md#commands) names them:

```
CLIENT add [-dev] URL[@TAG]     CLIENT remove NAME
CLIENT lock [-locked]           CLIENT sync [-locked] [-frozen]
```

It exits 0 or non-zero. [adapters/manyan](adapters/manyan) is Manyan's, which
spells `sync` as `manyan -sync`; write one for another program. A source is a
`file://` URL of a git repository the runner makes, so the client needs `git`
or its own reader of one.

## A case

`cases/NAME/` holds

| path | |
|---|---|
| `repos/R/N-TAG/` | the files of the next commit of repository `R`, tagged `TAG` (`HEAD`: no tag; `a+b`: two tags; `a!`: an annotated tag); `N` orders the commits. `N-TAG.links` lists `PATH TARGET` symbolic links to add, `N-TAG.submodules` the `PATH`s of submodules; `@Q@` in a name is made a `?` |
| `project/` | the project's files at the start |
| `cmds` | what to run, a line each: `run ARGS` (the client must succeed), `fail ARGS` (it must fail, and change nothing), `sh COMMAND` (in the project, with `$CASE` and `$REPOS`), `par A -- B` (two commands at once, their statuses in `$par1` and `$par2`), `locked ARGS` (the command, with another process holding the project's lock: it must wait, then succeed; needs `python3`) |
| `expect/` | files the project must hold, byte for byte; if it has `tlasm_modules/`, the project's holds those files and no other that is not a dot file |
| `absent` | paths the project must not have |
| `variants/` | files that `cmds` copies in |
| `needs` | `posix` (no Windows), `nonroot` |
| `known` | a requirement Manyan has yet to keep: the issue. The case must fail, and the run fails when it passes. `known.OS`: for one system (`known.darwin`). `flaky`: a race, which may pass |

In a file, `@REPO:R@` is the `file://` URL of repository `R` and
`@COMMIT:R:TAG@` the commit of its tag. The hashes in `expect/` were made by
a small independent program, not by Manyan.

## Not here

A client that reads a forge's archive (F15) needs a server to cut an archive
at: [tests/tlasm.py](../tlasm.py) does that for Manyan, with
`MANYAN_TLASM_FORGE`. Nor is there a case for a read error part way through
unpacking, which a client cannot be made to meet from outside.
