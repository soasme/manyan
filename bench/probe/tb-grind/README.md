# tb-grind probe (#1168)

Base: origin/lean-fast bec1044ebeac98551a17ccaf0462126c27bf5e74. Sandbox: 15 GB RAM, 4 cores, lean 4.34.0.

Measurement scaffold only (not the final change): `tla_grind` runs under `tla_grind_k`, which reads
`TLA_GRIND_K` (thousand heartbeats; unset = unbounded, as base) and, with `TLA_GRIND_LOG`, prints each grind's
heartbeats (thousands) to stderr. `tp.py TAG` compiles every committed tests/prove module (time, proved set);
`pk.sh K` compiles TLAPS-Bench Peterson (locks_auxiliary_vars) with the step cap at 3000000 (what #1338 would do).

## Base (K unset)
- tests/prove: 141 modules with a .lean and no `rejects:` (not 132), 0 compile errors, 197 `_holds/_spec/_toLtl` proved, total compile 1259.2 s (tp_base.json).
- Peterson at the base step cap 2000000: 1380.6 s, Typing/IndInvariant/Refinement all sorryAx (Typing_12 needs >2M; #1338 not merged).

## Grind cap K = 100000 (tla_grind under its own cap; measured under 3-4 concurrent lean processes, timings inflated)
- tests/prove: 0 lost (cmp.py: base vs k100000), total 1472.7 s vs 1259.2 s (contended; to be re-measured alone).
- Max heartbeats (thousands) of a grind that succeeded: tests/prove 80689 (TwoPhase), LamportMutex 81213, Peterson 68204, GCD 18058. So K below ~85k loses proofs.
- Peterson (step cap 3000000): Typing_holds proved (no sorryAx). Typing_12 at K unset contains ONE grind of 2327262 thousand heartbeats that succeeds (others 249137, 113640, 112119); under K=100000 it fails fast and `tla_finish` falls through to `tla_branch; all_goals tla_grind`, which proves the step. So Typing needs no K above 2.3M.
- Peterson at the base cap 2000000 (K unset): Typing/IndInvariant/Refinement sorryAx (Typing_12 needs >2M).
- LamportMutex_proofs K=100000 (profiler, concurrent): unfinished at 50 min; failing steps still cost 100-340 s each (TypeCorrect_12_24_qed 339 s, _35 328 s, _34 293 s, 12_23 174 s, 12_22 131 s, 12_21 120 s, 12_25_qed 115 s): many ~8 s capped grinds per step.
