# Mutants on #894 (216d2fd48, section 17.8 ENABLED of an instance)

Base: 216d2fd48 detached. Lean 4.34.0 from GitHub. No Java or jar was needed; nothing skipped for that.
Build: `lake build Manyanlib.Ref.Audit Manyanlib manyan-sem` succeeded (217 jobs), build.log.

## make mutants-sem (tests/ref_mutants.py)
Total 141, caught 141, survived 0, skipped 0.
The worker restarted after mutant 74 (the run was killed mid-mutant 75; source restored with git checkout). The
remaining 67 ran from a copy of the script that drops the first 74 (scripts/ref_mutants_resume.py), which
printed "67/67 mutants caught". Logs: mutants-sem.part1.log (74 caught, no SURVIVED/does-not-build line), mutants-sem.part2.log.

## make mutants-spec (tests/ref_spec_mutants.py)
**The script as committed does not run**: its precheck (`assert not bad`) fails, so `make mutants-spec` exits non-zero
with 0 mutants built (mutants-spec.log). Three mutants' source text no longer matches exactly once:
- "ENABLED A from any state" (Spec/Den.lean): `(a { cur := m.cur, nxt := t })` occurs twice in Den.lean (ENABLED line and `\cdot` line).
- "ENABLED A of the primes it is under" (Den.lean): same pattern, twice.
- "tden: an atom of the second step" (Spec/Temporal.lean): `  | _ => M.holds (M.den ρ e ⟨b 0, b 1, false⟩)` is gone; the atom is now `def atom ... := M.atomAt ρ e ⟨b 0, b 1, false⟩`.
Total 86. Run from a copy skipping those 3: 83/83 caught (mutants-spec.run.log).
The 3 re-run with the pattern made unique/updated, same bug: 3/3 caught (mutants-spec.three.log):
ENABLED mutants by Laws.law_enabled, Induction.prim_enabled, Complete.sem_enabled; tden by Temporal.atom_plain.
So 86 total, 86 caught by theorems, 0 survived, 0 skipped, but 3 only with patched patterns.

Survivors: none. The repo's mutants-spec target needs its 3 patterns fixed (not changed here; measure only).

FAIL (the committed `make mutants-spec` aborts at its precheck; every mutant, once applied, was caught)
