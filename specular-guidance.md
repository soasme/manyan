# Specular modeling guidance for Manyan

Guidance for [Specular](https://github.com/specular-org/Specular) runs on
Manyan (`specular run --guidance=docs/specular-guidance.md`), with
`SPECULAR_TLC_BACKEND=manyan`.

## Required

### Goal

- Find search bugs that make Manyan's report differ from TLC's: a lost or extra
  reachable state, a wrong count, a missed or invented error, a wrong trace, a
  hang or a crash. Focus on parallel, distributed, on-disk and resumed searches.

### Scope

- In scope: the search engine in `manyan.c`: forked workers sharing a
  fingerprint table (`worker_main`, `expand_batch`, `steal_batch`,
  `merge_level`, `init_parallel`); workers on other machines (`dist_*`,
  `-coordinator`, `-join`); states on disk (`-metadir`, `fp_spill`, `-fpmem`);
  checkpoints (`checkpoint_write`, `checkpoint_read`, `-recover`); the liveness
  search with workers (`scc_search`); the JIT loaded mid-run (`jit_compile`,
  `jit_load`); simulation (`simulate`).
- Boundaries/exclusions: what an expression means, parsing, level checking,
  `-fmt`, `-symbolic` and `-typecheck`. `lean/` (manyan-sem) and `tests/spec`
  check these against TLC. Exclude the bindings (Python, Rust, WebAssembly).

### Priority Questions

1. When a model is checked with `-workers N`, can the report differ from
   `-workers 1`: distinct states, depth, the error found or its trace length?
   Expected behavior: the same report, as `docs/manual.md` (Workers) states,
   with a shortest trace to the first error, as TLC finds it.
2. When a joined worker is slow, joins late, drops, or sends a partial or
   repeated message, can the coordinator lose or double-count states, hang, or
   report success?
   Expected behavior: the report of a local run, or a loud failure.
3. With `-metadir`, once fingerprints and states spill to disk, can a state be
   lost, counted twice, or a trace be rebuilt wrongly?
   Expected behavior: the report of an in-memory run.
4. When a check is killed at any point and resumed with `-recover`, can the
   final report differ from an uninterrupted run's?
   Expected behavior: the same report; a checkpoint is complete or not used.
5. When the JIT's code loads while workers are expanding, can a guard,
   action or invariant give a different value than the interpreter?
   Expected behavior: the same report with or without `-jit`.
6. Can a worker's crash, a signal or an evaluation error leave a child process,
   a lock, shared memory or files behind, or exit with the wrong status?
   Expected behavior: TLC's exit statuses (`docs/manual.md`, Exit statuses) and
   nothing left after exit.
7. Is what a spec reads of the search (`TLCGet`, `TLCSet` registers,
   `PickSuccessor`, `_POSSIBLE`, `-coverage`) the same with workers, joined
   workers, and after `-recover`, as `docs/manual.md` (Workers) states?
   Expected behavior: what it says; each expansion counts once.

### Must-cover Interactions

- `expand_batch` and `steal_batch` ↔ `merge_level` and `merge_found`, through
  the shared fingerprint table and batch queue.
- The coordinator's `dist_level` and `dist_merge` ↔ `dist_serve` and `dist_join`
  on each joined machine, with `checkpoint_due` between levels.
- `fp_spill` and the on-disk fingerprint set ↔ concurrent lookups by workers.
- `checkpoint_write` ↔ `checkpoint_read` and `-recover`.
- `jit_compile` and `jit_load` ↔ workers forked before and after the load.
- Consider: process death at any point, short writes and reads, full disks,
  reordered or delayed messages, signals, a worker that stops answering
  without closing its connection, a `gzip` that stops reading.

### Assumptions

- TLC 1.8.0's report is the expected one (`docs/standards/output.md`). The
  Makefile pins the jar.
- A bug is confirmed by a `.tla` and `.cfg` in `tests/spec` form, plus the
  command line whose report differs from TLC's, or from `-workers 1`.
- The machine is small: build with `make manyan PGO_TOOLS=` and run models
  through `tests/spec_runner.py`'s `guarded`, which caps memory and time.
- A finding is confirmed by a case in the suites that fails on the last
  release: `tests/spec` (run plain, with `-workers 4`, through
  `tests/distributed.py` and with `make test-jit`), `tests/recover_runner.py`
  (checkpoint and `-recover`) or `tests/worker_death.py` (how a check with
  workers ends). Say which one would hold it.

## Optional

### Known Incidents and References

- `docs/specular.md` lists every bug Specular has found, with its issue, fix and
  release. Check it before confirming a scenario; a known bug keeps its row.
- The fourth run (0.36.0): a `-join` worker trusts the coordinator's file
  records. A NUL in a name passed the path check (#621), and a short record is
  read past the message (#666).

- The fifth and sixth runs (early 0.37.0, 0.38.0) fixed or filed: with
  `-workers`, registers and counts of a level (#1466, #1467, #1469), a dead
  worker's claim (#1474) and `manyan_cancel` at the edges of a check (#1479,
  #1480); `-partitions` counts and output after a stop (#1670, #1680);
  `poll` taking EINTR as ready (#1673, #1738); tlasm writing outside the
  project (#1653) and changing `tlasm_modules` on failure (#1654). The
  sixth found many by hand that no model reached: flags that are accepted
  and do nothing, errors of reads, writes and archives nobody checks, and
  the release binary's differences from a source build. Ask for those too.
- `tests/tla` has no model of `-partitions`, `-fpstop`, the memory watcher
  or tlasm; the fifth and sixth runs' models are under `.specular/specs/`.
- `tests/tla`: TLA+ models of the search (`BFS`, `Workers`, `InitSlices`,
  `Liveness`, `Tableau`), checked against the C code by `make test-tla`. They
  may have drifted from `manyan.c`. Reuse them, and say where the code differs.
  Known drift (2026-12): `Tableau.tla` models a construction 1ad42860
  replaced; `Workers.tla` leaves out takeover, worker death and parts, and its
  `Stop` ends a part on any error where the code did so only for a returned
  status; `tests/tla_check.py` never reaches the worker path.
- `CHANGELOG.md` 0.23.0: with `-metadir` and workers, the liveness search could
  crash or hang, because forked workers shared a worker's own files.
- `CHANGELOG.md` 0.30.0, from the first run (Specular ledger ids): a dead
  worker hung the search or ended it by SIGPIPE (D-1, D-2); a part of no
  state woke the workers forever (D-3); an error raised as the search
  re-expanded a given-back state left the workers running the part (D-4); a
  late `-join` was never served (D-11); a joined worker ran IO in its own
  folder (D-13); `PickSuccessor`'s explored marks were the search's alone
  (D-14); `-metadir` with one process punched unexpanded recovered states
  (D-22); `-fpmem` was not kept with workers on small levels (D-25); a check
  failing after a checkpoint deleted it (D-28, D-33); checkpoints lost
  registers, `_POSSIBLE` counts, the states expanded and coverage (D-29 to
  D-32); an invariant's `TLCSet` effects counted twice when a worker gave
  back a state (D-7: reproduce it with a step a worker cannot take, such as
  `TLCGet("all")`; `RandomElement` is drawn by workers);
  `TLCGet("config").worker` was the processes used (D-10); `-jit`
  compiled a tuple bound that `fast_fits` leaves out (D-40) and its compiler
  held the worker pipes (D-41); a level after one state of many successors
  sized the claim table by their product, up to 4 GB (D-9); a worker whose
  results were full wrote Init slice headers past them (D-5) and, with
  `-coverage`, exited for want of room for its counts (D-6). Reproduce D-5
  and D-6 with `make test-claims`' build (`RESULTS_LOG2`), not Windows. Also
  fixed: a full `-metadir` disk killed the check by SIGBUS (D-24); a damaged
  checkpoint header overflowed the heap (D-35); `-jit` closed its file twice
  on a failed flush (D-45); a joined worker exited 0 when its coordinator
  vanished (D-19), read `"duration"` by its own clock (D-15), and one of
  another byte order hung (D-18); `accept()` out of files spun (D-20);
  `-simulate` ignored `-recover` (D-38); signals left workers, cc and files
  (D-42, D-44); exit status 1 was undocumented (D-47).
- Open from the first run: a recovered coordinator recomputes the level's
  counts mid-level (D-16); checkpoints under `-metadir` write the store's
  freed bytes (D-39). For the maintainer: no timeout or keepalive for a
  joined worker that stops answering (D-12); `-simulate -depth 0`, a negative
  depth and `num=-2` differ from TLC (D-48, D-49), and `-depth -1` prints the
  whole behavior where TLC prints the last state (D-50); the trace printed
  when a step cannot be replayed differs between memory and `-metadir`
  (D-23). Found while confirming: with forked workers an initial state's
  invariant sets one worker's `TLCSet` register, where TLC's main thread
  (and a build that cannot fork) sets every worker's.

### How to Run It

From the first run (2026-12-17, about $170 and 9 hours, half of it
confirmation; 52 findings, 40 reproduced, none of those wrong).

For the agents:

- Keep scratch files in the run's directory (`TMPDIR` there), never `/tmp`,
  and remove them when the phase ends. The first run left `/tmp/manyan-a`
  to `-f`, `/tmp/jt1`, `/tmp/mexp` and more, and filled the disk twice.
- A model checked with `-continue` keeps its first few violations, not
  all: one output reached 1.3 GB.
- A repro script takes the binary to test (`repro.py MANYAN`), exits 1
  when the bug triggers and 0 when not, and uses Python's timeouts, not
  GNU `timeout` (macOS has none). It does not build a tree. Then it runs
  unchanged against the last release and the fix.
- Before confirming a scenario, look it up in the ledger: a known defect
  keeps its `D-n` and gets no second entry. Scenarios 1 and 7 of the first
  run were D-9 and D-41 again.
- Severity, for a model checker: Critical is a verdict, count or trace
  silently wrong; High is a hang, crash, wrong exit status or files left;
  Low is a message or a document. A difference from TLC that is a choice
  is marked a choice, with no severity. A finding not reproduced is at
  most Medium. The first run rated 38 of 45 Critical or High.
- Besides hunts aimed at a candidate, run some against the Priority
  Questions alone, and mark what only a model found. In the first run
  every model violation was a ledger candidate already.
- A finding that needs another host (arm64 memory order, D-8) says which,
  with a repro to run there: the maintainer has an arm64 Mac.

For whoever runs it:

- Keep 20 GB free. Confirmation makes a full worktree per finding (52 of
  them, 1.85 million files, none edited): remove them once confirmation
  ends (`git worktree remove`). Until then the classification phase's stop
  gate times out scanning for pid files and writes `BLOCKED.md` though its
  work is done.
- Cap what a hunt prints. A hunt that runs with `-C` (continue after an
  error) on a model whose invariant fails in most states writes every
  violation, 55 KB each: the third scan's wrote two 6.7 GB logs in ten
  minutes and filled the disk. Run such a hunt with a size limit, or drop
  `-C`, and watch free space.
- Start it with `setsid nohup`. A SIGTERM of unknown origin ended the first
  run at 04:37; `--run-id` resumed it, after killing a repro's leftover
  coordinator by hand. Before resuming, look for leftover `manyan`
  processes.
- Then port each reproduced finding into the suites (see Assumptions),
  run it on the last release and the fix, and update Known Incidents.

### Suggested Starting Points

- `docs/manual.md`: Workers, Workers on other machines, `-metadir`,
  `-checkpoint`, `-recover`.
- `tests/distributed.py`, `tests/recover_runner.py`, `tests/worker_death.py`,
  `tests/tla_check.py`.
- Ask what the last run did not reach: `scc_search` with workers and
  `-metadir`, `-simulate` with workers, the coordinator with `-continue`, and
  a checkpoint taken during the liveness search.
