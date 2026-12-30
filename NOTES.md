# sem7-g: ENABLED in the next-state action (row 33, PrimedEnabled / Primed)

Status: stopped at the analysis, no proof changed, no golden changed (proofs.out still 657/731).
Toolchain setup works (elan-init.sh from raw.githubusercontent.com, lean-4.34.0-linux.tar.zst from the
GitHub release, python zstandard, `elan toolchain link`); run `lake build Manyanlib.Ref.Audit` from the repo root
(the lakefile is at the root, not in lean/). The baseline build is ~125 modules; Correct/Complete are the slow ones.

## What the goldens need

* `PrimedEnabled`: `Next == x' = x + 1 /\ (ENABLED A)'`, the primed `ENABLED` is a conjunct inside the action.
* `Primed` (P:70): `ok' = ... /\ ENABLED (x' = ~x /\ [<<x>> EXCEPT ![1] = @'] = <<~x>>)`, unprimed `ENABLED` nested in a
  conjunction in a primed assignment. (`Forms` P:72 has no ENABLED: its failure is `h is not of the fragment`, a different
  gap; not this unit.)
* `RecActionArg` (P:101): `ENABLED A` where `A` is an operator parameter of a recursive operator.

## No route that avoids a Core constructor was found

`specOk?` demands `core? θ O Rs a.1` of each `md.box` action (Decide.lean ~2438), and `Core` (Fragment.lean:364) has no `ENABLED`
(`AtomE.enabled` is only for temporal atoms/invariants, Complete.lean:2020). The `ENABLED` sits *inside* the action (under `/\`, `'`),
and for `(ENABLED A)'` its value depends on the next state `t` that `Gen` enumerates, so it cannot be folded to a constant before
the enumeration (the unprimed one could be, but `Primed` also needs `@'` handled in the same module, and a fold would be a
second reading of ENABLED to prove). So `ENABLED` must join `Core`, with `eval_rep` (Correct.lean:575) proving it.

## The exact lemmas, in the order a follow-up should do them

1. `Core.enabled` (Fragment.lean, new constructor), the smallest form that avoids the R-weakening lemma:
   `| enabled {O R y} : R = [] → (∀ x, θ.recs x = false) → Core θ O [] y → Core θ O R (.op "ENABLED" [y])`
   (no recursive function in scope, and no recursive operator in the module: `RecActionArg` stays open, as 33b found; the
   `R = []` / `recs` guard is what replaces the ~100-constructor R-weakening of a reach flag). Then fix each exhaustive match on
   `Core`: Fragment.lean ~2328 (`prime`), ~2447 (`appMap`), Complete.lean 86-223 (`op_known`/`act_inv`-family: `ENABLED` is
   not in `coreOps`, so add it as an `exact absurd ... hf`/`.inl` arm like `appSelf`), Correct.lean:791 region (eval_rep), and the
   Bool mirror `core?` + its soundness (Decide.lean) .
2. The circularity (the real work). `enabled_oracle_rep` (EnabledRep.lean:128) takes `enabled_rep`, which calls `ev_sound`
   *in the blind world `w₀`*. If `eval_rep`'s new `ENABLED` case calls `enabled_oracle_rep`, it needs `ev_sound` at `w₀` while
   it is being proved at `w`. Split: (a) `ev_both` for a world with `w.enabled = none` first: the `ENABLED` case is vacuous
   (`Ctx.op` gives `unknown`, see `enabled_oracle_rep`'s `simp only [hen]`); (b) `ev_both` for a world with
   `w.enabled = some (enabledAt (tie Oracle.exec w₀ k))`, `w₀.Blind w`, taking (a) at `w₀` as a hypothesis; (c) `ev_sound`
   callers (`sem_sound` Correct.lean:2536, `atomE_den`, Gen's genStates_* in EnabledRep) get the world facts they already
   have (`hen`, `hst`, `hb`). Statement to add to `eval_rep`/`ev_both` as hypothesis:
   `(hE : ∀ k w₀, w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) → w₀.Blind w → k + 1000 ≤ N ∧ EvBothAt w₀)`
   (N ≥ k+1000 must be threaded: `sem_sound` uses `N := n`, so the top call must pick N ≥ k+1000).
3. `Gen`: `genStates_vars`/`genStates_ok` (used by `enabled_rep`) and the module-level `modelStep` correspondence must accept an
   action with an `ENABLED` conjunct: `Gen` leaves it to the final `ev` check at the complete next state (Fast.lean:1887 answers
   `ENABLED` primed only once the next state is complete), so the lemma is "a conjunct whose evaluation needs the complete
   next state filters, never assigns" for `genStates` on `.op "/\\"` with an `ENABLED`/`'` conjunct.
4. Only then: goldens `PrimedEnabled`, `Primed` in tests/ref/proofs.out (not touched here), Audit.lean line for the new
   headline statements, README.md paragraph on row 33 replaced.

No trusted file needs a change for this: `den`'s `ENABLED` and `'` (Den.lean) already read `ENABLED A` as `ofProp (∃ t, holds (den A {cur := m.cur, nxt := t}))` at the moment `m`, and `'` shifts the moment, which `enabled_oracle_rep` already uses at a moment `m` with `m.cur` given (its `hmc`).
