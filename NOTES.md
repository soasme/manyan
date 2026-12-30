# sem7-d (kinds-per-let): stopped, no lines moved

Targets (still "not proved"): KindsScopeSame, KindsScopeReach, KindsScopeClaims B, kinds.txt lines 1, 3, 4.
No Lean was changed. Toolchain setup works (elan-init.sh + lean-4.34.0 tarball via GitHub, `elan toolchain link`); `lake build Manyanlib.Ref.Audit manyan-sem` was started but not needed.

## Why a better θ alone cannot do it
`Kinds.params : String → List Bool` is read by name in the checker itself, not only in `kindsOf`:
`core?`/`setE?` letIn case (`opsIn ps (θ x)`, `θ.sets x`, `θ.recs x`, Decide.lean:261-277, 332-338) and every call
(`kindAt θ o j`, Decide.lean:196,376). The proofs carry one θ for the whole expression (`Core θ O R e`,
`SetE`, `FinSet`, `EnvRep`'s `op` case, `OpBound`; Fragment.lean:364-521, 745-800).
In `(LET F(a) == a IN n = 1) /\ (LET F(S) == 1 IN F({1} \X {2}) = 1)` the first F needs `[false]`
(`a` is read as a value, so `a ∈ O` makes `core?` refuse the body `a`) and the second needs `[true]`
(the call's argument is a set expression, `kindAt θ F 0 = false` demands `Core`). No single list
serves both, whatever kindsAt picks. The same holds across definitions (Claims B: `kindsAt` is one guess
for the module, "the first's kinds stand for both", Decide.lean:2162-2168).

## The missing piece (two routes; the first is the smaller)
1. Scoped kinds in the fragment. `Core.letOp`/`SetE.letOp` (Fragment.lean:405, 519) take the LET's kinds
   as data and check the body under a θ that has them:
   `Core.letOp (ks : List Bool) ... : Core (θ.letKinds x ks) (x :: O) R body → Core θ O R (.letIn x ps d body)`,
   with `Kinds.letKinds x ks := { θ with params := fun y => if y = x then ks else θ y }` (sets/recs/fcns alike),
   and the `core?` letIn case guessing `ks` from the LET itself (the `params` fixpoint of `kindsOfGen`,
   run on `d` and `body` only, outer names read from θ).
   This turns θ in `Core`/`SetE`/`FinSet` from a parameter into an index, and `EnvRep.op`/`OpBound`
   (`∀ j, kindAt θ x j = true → ks.getD j false = true ∧ …`) already carry a per-LET `ks`, but check
   it against the global `θ x`: that premise must become the LET's own. Every `induction` over
   Core/SetE/FinSet in Fragment.lean (3257 lines, 323 mentions of θ) and `core?_sound`/`setE?_sound`
   (Decide.lean) is touched. Estimated several days, not two hours.
2. Rename before checking. `uniq : Expr → Expr` giving each LET a fresh name, and
   `theorem den_uniq (M) (ρ' : Scope U) (e : Expr) : M.den ρ' (uniq e) = M.den ρ' e`
   (new file `Ref/Spec/Rename.lean`; `M.den` is Spec/Den.lean, trusted, so only imported, not edited),
   plus the same for ref's evaluator, since `model_*` theorems relate `tie Oracle.exec w n` on the
   original defs. Neither lemma exists; the evaluator one is the larger.

## Next run, first
Decide between 1 and 2 with the owner; if 1, start with `Kinds.letKinds` and `Core.letOp` only for
the operator-with-parameters case, keeping the `ps = []` cases as they are, and see what `Core.mono`-style
lemmas (Fragment.lean around 1150-1500) break. Do not start from `kindsOfGen`: nothing there is wrong.
Not run in the sandbox: TLC jar, leanchecker, make test-sem, mutants (no change made).
