# probe: lower `tla_bounded` budget in manyan-sem prove steps (#1168)

Base origin/lean-fast 81f6e884 (contains 1fde9b415). Lean 4.34.0. Only the two `tla_bounded 4000000` literals in
lean/Manyanlib/Ref/Proof.lean were changed per variant N; no source change is pushed.
132 modules of tests/prove with a committed .lean; each: `manyan-sem prove X.tla > X.N.lean`, then `lake env lean -M 2048`, one at a time.

- `result.N.tsv`: module, gen_s, compile_s, rc, peak_kb, cap_mb (cap of the last attempt), sorry_theorems (names on `declaration uses sorry` lines).
- `lost-proofs.txt`: per N, steps open at N but closed at baseline 4000000 (LOST), and total compile seconds.
- `result.4000000.cap2g-only.tsv`: first baseline pass at the 2 GB cap alone, kept for the record: 17 modules die there (import alone is ~1.9 GB).

Deviation: a module that fails under 2 GB with a memory error is rerun at `-M 8192`. All 17 such modules at baseline
(Card FairInline* FairOne* FairSet* InstRecord* MutexHide MutexLock* NoWitness TwoPhase) did, and later N started those at 8192 directly.
Compile seconds for those include no failed attempt.
