# Specular modeling guidance for Manyan: what changed for 0.36.0

This REPLACES the other `docs/specular-guidance*.md` files and the "Specular
analysis" section of `AGENTS.md` for this run. Where they disagree with this
file, this file wins. This is the fourth scan. The third ran on next-0.36 at
1567f70a; this one runs on 6a7b2c25 (0.36.0).

## Required

### Goal

Find bugs in what changed: a wrong verdict, count, trace, exit status or file;
a valid input rejected or an invalid one accepted; a crash, memory error, hang,
or a file left behind. Prefer what a user would hit.

### Scope

Read `git diff 1567f70a..HEAD -- manyan.c manyan.h examples/pyspec/manyan_pyspec`,
`git log 1567f70a..HEAD` and the CHANGELOG's 0.35.1, 0.35.2 and 0.36.0 entries
first. In scope:

1. pyspec (`examples/pyspec/manyan_pyspec/`, `examples/pyspec/README.md`,
   `docs/frontend.md`): the lowering of a Python-syntax specification to the
   IR. It has never been modelled. Compare a spec written in Python with its
   TLA+ twin: verdict, counts, state graph, trace. Look for a construct that
   lowers to another meaning (scoping, shadowing, binders, `UNCHANGED`, priming,
   fairness, `ENABLED`, INSTANCE, cfg files, operator precedence), and for one
   accepted and silently dropped.
2. Liveness and properties: with a VIEW, a fair step counts only if its
   successor keeps the property's negation (#496); the finite counterexample of
   the temporal checks after an invariant violation (#495); the other conjuncts
   of a SPECIFICATION (#337); quantified instance properties (#378); a
   RECURSIVE temporal operator that never ends (#377); ASSUME PROVE as a
   PROPERTY (#452).
3. The configuration reader and its values (#389, #390, #391, #392).
4. Workers and checkpoints: each part of a level sized by the successors of the
   part before (#350); a checkpoint ends with the sums of its bytes (#351); a
   `-join` worker refuses a path as a file name (#339).
5. tlasm and `-backend`, only what the fixes since the third scan changed (#318
   to #324, #326, #336, #340, #341, #348). Use a local fake index; never
   download from the network except what the tests do.
6. The IR and the library: #338, #345, #294, and state kept between two checks
   in one process (`reset_check` and every file-scope mutable global; #502 is
   the lint for it, so report a real wrong behaviour, not a missing reset).
7. `BagIn` as TLC a121004 computes it; the exit codes of #283 and #290 (a
   failing Assert, a state that cannot be fingerprinted); `-memory` on Linux
   (#292).

Out of scope: `-mcp` (unchanged), what the earlier scans covered and no later
change touched, `manyan-sem prove` and `lean/` except as an oracle.

### Already known

Before confirming a scenario, search `docs/specular.md` (every earlier finding,
including "Not reproduced, not a bug, or folded") and a dump of the GitHub issues (every
GitHub issue, open and closed). A known bug is not a finding. Many differences
from TLC in liveness, VIEW and the configuration are filed already. Also do not
report anything `tests/spec` pins, what a `make fuzz-*` target compares, or
`docs/manual.md` "Limitations" and "TLA+ or TLC: -strict". A difference from TLC
where TLC throws a Java exception is intended.

### Oracles

- TLC a121004 (`make tla-tools`) with CommunityModules, for every default
  answer: `java -Xmx768m -cp .obj/tla/<TLA_REV>/tla2tools.jar:.obj/CommunityModules-*/modules.jar tlc2.TLC -workers 1 M.tla`
  run in the model's directory.
- `manyan-sem` (Lean) is the oracle of `-strict`; `unknown` decides nothing. Do
  not build it: a Lean build is too large for this machine now.

### Rules of the machine (a release gate is running here; it must survive)

- 4 cores, 4 GB of RAM, about 9 GB of disk, shared. Run one model check at a
  time, under `nice -n 19`, Manyan with `-memory 1000M` and a `timeout`; Java
  with `-Xmx768m`. Stop anything of yours that passes 1 GB. No `make -j`, no
  `make test`, no fuzzers, no sanitizer or PGO builds of the whole suite.
- Never kill a process you did not start.
- A hunt with `-C` prints every violation; cap its output (`| head -c 1m`) or
  drop `-C`.
- Never file, comment on or edit GitHub issues or PRs, never `git push`, and do
  not call the GitHub API: `docs/specular.md` and the dump of the issues are what you need.
- Keep scratch files in the run's directory (`TMPDIR`), never `/tmp`; delete
  large outputs. Confirm in a worktree and remove it with `git worktree remove`
  when done: no extra copies of the repository.
- A repro takes the binary to test as its argument, exits 1 when the bug
  triggers and 0 when not, and uses timeouts. Say if it reproduces on v0.35.0.
- Severity: Critical, a verdict, count, value or trace silently wrong, or a
  security problem; High, a crash, hang, wrong exit status or files left; Low,
  a message or document. A difference from TLC that is a choice gets none.

## Optional

### Modeling advice

Model what has real state and ordering: the claim table and parts of a level,
the checkpoint write and recover, the VIEW fair-step graph, tlasm's writes,
globals across two checks in one process. The pyspec lowering and the
configuration reader are sequential functions: differential tests against TLC
are the evidence there. Keep the candidate list to the 25 most promising.
