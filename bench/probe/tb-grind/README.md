# tb-grind probe (#1168)

Base: origin/lean-fast bec1044ebeac98551a17ccaf0462126c27bf5e74. Sandbox: 15 GB RAM, 4 cores, lean 4.34.0.

Measurement scaffold only (not the final change): `tla_grind` runs under `tla_grind_k`, which reads
`TLA_GRIND_K` (thousand heartbeats; unset = unbounded, as base) and, with `TLA_GRIND_LOG`, prints each grind's
heartbeats (thousands) to stderr. `tp.py TAG` compiles every committed tests/prove module (time, proved set);
`pk.sh K` compiles TLAPS-Bench Peterson (locks_auxiliary_vars) with the step cap at 3000000 (what #1338 would do).

## Base (K unset)
- tests/prove: 141 modules with a .lean and no `rejects:` (not 132), 0 compile errors, 197 `_holds/_spec/_toLtl` proved, total compile 1259.2 s (tp_base.json).
- Peterson at the base step cap 2000000: 1380.6 s, Typing/IndInvariant/Refinement all sorryAx (Typing_12 needs >2M; #1338 not merged).
