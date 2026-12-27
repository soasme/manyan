# tb-grind probe (#1168)

Base: origin/lean-fast bec1044ebeac98551a17ccaf0462126c27bf5e74. Sandbox: 15 GB RAM, 4 cores, lean 4.34.0.

Method (the scripts were sandbox paths and are not kept):
- Scaffold: `tla_grind` wrapped in a tactic that read `TLA_GRIND_K` (thousand heartbeats, unset = unbounded) and, with
  `TLA_GRIND_LOG` set, printed each grind's heartbeats to stderr. Each K was one rebuild of `Spec/Tla.lean`.
- tests/prove: compile every committed `tests/prove/X.lean` that has a `.tla` without a `rejects:` line with
  `lean -M 8192`, append `#print axioms` for each `_holds/_spec/_toLtl` theorem, and count those on the three axioms
  `propext`, `Classical.choice`, `Quot.sound`. Compare the proved set and the time per module, base against head.
- Peterson: the generated `locks_auxiliary_vars` proof with the step cap 2000000 replaced by 3000000, compiled with
  `lean -M 8192 -DElab.async=false`, 3000 s cap.
- LamportMutex_proofs: the same flags plus `-Dtrace.profiler=true -Dtrace.profiler.threshold=2000`. For a single step,
  every other `first | ...` line in the file is replaced by `sorry`.

## Base (K unset)
- tests/prove: 141 modules with a .lean and no `rejects:` (not 132), 0 compile errors, 197 `_holds/_spec/_toLtl` proved, total compile 1259.2 s .
- Peterson at the base step cap 2000000: 1380.6 s, Typing/IndInvariant/Refinement all sorryAx (Typing_12 needs >2M; #1338 not merged).

## Grind cap K = 100000 (tla_grind under its own cap; measured under 3-4 concurrent lean processes, timings inflated)
- tests/prove: 0 lost (base vs k100000), total 1472.7 s vs 1259.2 s (contended; to be re-measured alone).
- Max heartbeats (thousands) of a grind that succeeded: tests/prove 80689 (TwoPhase), LamportMutex 81213, Peterson 68204, GCD 18058. So K below ~85k loses proofs.
- Peterson (step cap 3000000): Typing_holds proved (no sorryAx). Typing_12 at K unset contains ONE grind of 2327262 thousand heartbeats that succeeds (others 249137, 113640, 112119); under K=100000 it fails fast and `tla_finish` falls through to `tla_branch; all_goals tla_grind`, which proves the step. So Typing needs no K above 2.3M.
- Peterson at the base cap 2000000 (K unset): Typing/IndInvariant/Refinement sorryAx (Typing_12 needs >2M).
- LamportMutex_proofs K=100000 (profiler, concurrent): unfinished at 50 min; failing steps still cost 100-340 s each (TypeCorrect_12_24_qed 339 s, _35 328 s, _34 293 s, 12_23 174 s, 12_22 131 s, 12_21 120 s, 12_25_qed 115 s): many ~8 s capped grinds per step.

## Final (head = constant 100000 in tla_grind; tla_bounded unchanged)
Sandbox: 15 GB, 4 cores, lean 4.34.0, `lean -M 8192`. Timings are with 2-4 lean processes at once on 4 cores (base and head side by side), so
absolute numbers are inflated.
- tests/prove/check.sh: exit 0 for base and head, no golden changed; 1410.5 s base vs 1418.1 s head (+0.5%, run side by side).
- tests/prove compile (141 modules): 0 lost (197 / 197 `_holds/_spec/_toLtl` proved), 1436.4 s base vs 1427.1 s head (-0.6%); the largest ratios are 1.1-1.2 on modules of 6-8 s (<= 1.7 s absolute).
- Peterson (locks_auxiliary_vars; step cap 3000000 applied to the generated file, as #1338 would): base 1891 s (contended 4-way), K=100000 629 s;
  Typing_holds proved in both, 18 open steps in both. At the base step cap 2000000 Typing is not proved (Typing_12).
- Typing_12's grinds at K unset (thousand heartbeats): 249031, 113640, 112119, and ONE of 2327215-2327262 that succeeds. K does not need to exceed it:
  under K in {100000, 200000, 400000, 1000000} that grind fails at the cap and `tla_finish` goes on to `tla_branch; all_goals tla_grind`, which closes the step.
  Typing_12 alone, step cap 3000000: K unset 554 s, K=100000 not timed alone, 200000 323 s, 400000 404 s, 1000000 567 s; proved at each. At K=100000 it also proves at step cap 3000000 but not at 1000000 / 500000 / 250000.
- Largest grind that succeeded (thousand heartbeats): tests/prove 80689 (TwoPhase), LamportMutex 81213, Peterson 68204. K below ~85000 would lose proofs; K=100000 is the smallest of {100000, 200000, 400000, 1000000} and loses none, so the larger K were not run over tests/prove or Peterson whole.
- LamportMutex_proofs (profiler, -DElab.async=false, 3000 s cap, 3 lean processes at once): K=100000 did NOT finish: timeout at 3000 s, after 419 of 658 theorems
  (it was in BasicInvariant_12_21_3a/32, line ~22767 of 25074; 3a alone took 471 s); 30 steps fell to sorry by then. K unset: probe/lamport-full also timed out at 3000 s.
- The seven failing TypeCorrect steps alone (file with every other proof replaced by sorry, base vs head side by side): wall 1835 s base, 1500 s head.
  Per step, base -> head, seconds: 12_24_35 702 -> 310, 12_24_qed 322 -> 321, 12_24_34 181 -> 275 (slower: the capped grind falls through to `tla_branch; all_goals tla_grind`, one capped grind per branch), 12_25_qed 118 -> 113, 12_23 140 -> 106, 12_21 108 -> 103, 12_22 93 -> 90.
- A per-step shared window (`tla_bounded` taking the heartbeats an earlier alternative used off the next one's budget, with K=100000; branch not in this PR): the same seven steps 939 s (12_24_34 179, qed 175, 35 173), tests/prove 0 lost, Peterson Typing proved (18 open),
  but the full file still timed out at 3000 s in the same BasicInvariant_12_21_3a/32 region.
