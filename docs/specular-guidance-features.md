# Specular modeling guidance for Manyan: features added since the last scan

This REPLACES `docs/specular-guidance.md` and `docs/specular-guidance-semantics.md`
and the "Specular analysis" section of `AGENTS.md` for this run. Where they
disagree with this file, this file wins. Those two scanned the distributed
search (0.29.3) and the TLA+ semantics (0.32.3, run `manyan-sem-1`, 2026-12-21).
This run scans only what Manyan gained after 0.32.3, on branch `next-0.36`.

## Required

### Goal

Find bugs in the features below: a wrong verdict, count, trace, exit status or
file; a valid input rejected or an invalid one accepted; a crash, memory error,
hang, or a file left behind. Prefer what a user would hit.

### Scope

Read `CHANGELOG.md` (0.33.0 to Unreleased) and `git log v0.32.3..HEAD -- manyan.c
manyan-std.c manyan.h` first. In scope, each with how to reach it:

1. tlasm, the spec manager (`docs/tlasm.md`, `tests/tlasm.py`): `manyan -add`,
   `-remove`, `-lock`, `-sync`; `tlasm.json`, `tlasm.lock`, `tlasm_modules/`;
   version ranges, tags, commits, a `file://` package, a manifest with
   `backends`; a check that finds modules in `tlasm_modules/`. `tlasm_command`,
   `tlasm_root`. Look for a wrong resolution, a lock that does not pin, a
   write that leaves a half file, a path that escapes the root.
2. `-backend NAME[@VERSION]`, `-backend-list`, `-backend-install`,
   `-backend-remove`, `-backend-pin` (`docs/backends.md`, `tests/backends.py`):
   Manyan's options in each checker's spelling, the exit status Manyan reports,
   the SHA-256 check of a download, the pin in `tlasm.json`. Use a local fake
   index; never download from the network except what the tests do.
3. The result API: `-result`, `ManyanResult`, values held for a state variable
   (filters, lazy functions, sets, records) copied out of the search's arena.
4. The IR: `manyan_ir_*` in `manyan.h` builds a model in memory and checks it
   in process (`docs/frontend.md`, `tests/ir*`): a module built by the IR
   against the same module parsed from text.
5. `-strict` additions: temporal formulas past TLC's fragment (`<><<A>>_v`,
   `[][A]_v` nested anywhere, `F -+-> G` of safety formulas), `\EE` and `\AA`
   over a small finite domain (`docs/strict.md`), `-strict -lint` machine
   closure warnings, a user's module of a standard name under `-strict`.
6. `-vacuity` and `-minimize` (`tests/vacuity*`, `fuzz-minimize`): a warning
   that is wrong (an action called never enabled that is enabled), a missed one,
   a counterexample that is not shortest or not a counterexample.
7. `-timeout SECONDS` and `-memory SIZE`, the limits in the libraries
   (`tests/limits.py`): a check ending at its limit with files left, the wrong
   exit status, a limit ignored by workers or a liveness search.
8. Workers, `-coordinator`, `-join`, `-metadir`, checkpoints after 0.32.3: a
   level's claim table, a joined worker silent for a minute, a `-metadir`
   checkpoint that leaves out states expanded and let go, a behavior through a
   state its step cannot make again. These came from the first scan's fixes
   (D-12, D-16, D-23, D-39, D-48..D-50): look for the next layer, not the same.
9. Liveness after 0.32.3: under VIEW or SYMMETRY the successors generated again
   per state (#167, #240), the lasso printed as TLC 8650790 prints it,
   `WF_<<x,y>>(A)` with `y'` unassigned (#253), `\E`/`\A` over an empty set in a
   temporal formula (#255), POSTCONDITION errors (#203), constant VIEW order
   (#204), the nested expressions after an error (#213, #218, #221), the
   statistics after an error (#214), VIEW with ALIAS (#217), `-continue` after
   an error in CONSTRAINT or VIEW (#219).
10. `manyan-sem prove` and `lean/` are out of scope except as an oracle.

Out of scope: what the last two scans covered and fixed (the CHANGELOG lists
each with its `Specular D-n` or `CR-n`), the bindings except `ManyanResult`,
`-fmt`, `-typecheck`, `-symbolic`.

### Oracles and what is covered

- TLC at 8650790 (the v1.8.0 jar rebuilt 2026-12-24; `make tla-tools`) with
  CommunityModules, for every default answer:
  `java -cp .obj/tla/<TLA_REV>/tla2tools.jar:.obj/CommunityModules-*/modules.jar tlc2.TLC -workers 1 M.tla`
  run in the model's directory, under a heap cap (`-Xmx1g`).
- `manyan-sem` (Lean) is the oracle of `-strict`; `unknown` decides nothing.
- Do not report: anything `tests/spec` pins, what a `make fuzz-*` target
  compares, `docs/manual.md` "Limitations" and "TLA⁺ or TLC: -strict", anything
  in the CHANGELOG, or in GitHub issues (READ them: `gh issue list -R
  soasme/manyan --state all`). A difference from TLC where TLC throws a Java
  exception is intended.

### Rules of the machine

- Never file, comment on or edit GitHub issues or PRs, and never `git push`.
- 4 GB of RAM and about 10 GB of disk are shared with other jobs: do not kill
  processes you did not start. Run Manyan and TLC under `timeout 60` and
  `ulimit -v 2000000` (not Java: cap with `-Xmx1g`). One Java at a time.
- Keep scratch files in the run's directory (`TMPDIR` there), never `/tmp`;
  delete large outputs. Confirm each finding in a worktree, and remove it with
  `git worktree remove` when done: no extra copies of the repository.
- A repro takes the binary to test as its argument, exits 1 when the bug
  triggers and 0 when not, and uses Python timeouts. Say if it reproduces on
  the v0.35.0 release too.
- Severity: Critical, a verdict, count, value or trace silently wrong; High, a
  crash, hang, wrong exit status or files left; Low, a message or document.
  A difference from TLC that is a choice gets none.

## Optional

### Modeling advice

Model what has real state and ordering: tlasm's manifest, lock and
`tlasm_modules/` as they change under `-add`, `-remove`, `-lock`, `-sync`;
the backend pin and download cache; the limits' timers against workers and
checkpoints. Everything else is a sequential function: differential tests
against the oracle are the evidence. Keep the candidate list to the 30 most
promising, each with a two-to-twenty-line spec or a command that shows it.
