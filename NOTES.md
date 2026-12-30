# sem8-d (kinds-per-let, route 2): the `den` half is proved; the evaluator half is not

Targets still "not proved": `KindsScopeSame`, `KindsScopeReach`, `KindsScopeClaims B`
(`tests/ref/proofs.out`). No line moved: nothing yet runs the proof route on `uniq e`.

## Done: `Ref/Spec/Uniq.lean`, `den_uniq` (listed in `Ref/Audit.lean`)
`Expr.uniq e` writes each `LET`'s operator, and each use of it, under a name of its own:
`uniqName L path x` = `L` times `#`, then the `LET`'s place in `e` (`path`), then `/x`; `L` is longer than every name
`e` writes (`Expr.written`) plus the four names `Den.lean` reads as they are (`specials`: `@`, `$self`, `$any`,
`SelectSeq`), so no new name is one `e` writes, and a `LET` stands under the names of the `LET`s it is in, each shorter
(the proof reads lengths, not text). Two `LET`s of one name at two places get two names. A name a quantifier, `LAMBDA`
or parameter binds again is left alone (`shadow`); `LET`s of a special name are not renamed.
`theorem den_uniq (e : Expr) (ρ : Scope U) : M.den ρ e.uniq = M.den ρ e`: any scope, no hypothesis on `e`
(`den_uniqAt` is the general statement, with the invariant `UOk` on the renaming so far and the relation `URel` of the
two scopes; `Rename.lean`'s `den_rename` could not be reused: it needs the binders of `e` apart from the names
renamed, which no spec with two `\A x` has). 9 mutants of `Uniq.lean`'s definitions are in `tests/ref_spec_mutants.py` (9 of 9 caught).

## Not done: `(tie ...).ev σ ρ (uniq e) = (tie ...).ev σ ρ e`
Not started beyond reading; it is not a small step after the `den` one:
1. `ev` is not the only thing that reads `ρ`: `Ctx.op`, `binder`, `update`, `constLevel`, `unchanged`, `arg`, the world's
   `enabled` callback (`c.w.enabled σ ρ e`) and `c.w.states` all take the environment and expressions, and the closures
   in `ρ` (`Def.expr d ρ'`, `Def.op ps d ρ'`) hold expressions of the renamed run. The statement needs a relation of
   environments closed under closures (a name map as `URel`, applied under each closure), proved by induction on the
   fuel of `tie`, and a hypothesis that the world's callbacks respect it.
2. Where `ev` reads *names* instead of values, renaming a `LET` can change what it does: `Expr.predOnly`/`byPred`
   (`Sem.lean:471-490`, used at `:766` to keep `f[x \in Nat]`) refuse a `LET` named like `f` or `x`; `mentions?`
   (`:496`), `namesIn`/`reaches`/`cyclic?` (`:524-562`, read by `constLevel` for `UNCHANGED`) count a `LET`'s
   name. After `uniq` those can answer the other way (the fresh name is not `f`, `x`, nor a definition's), so the equation
   may be an inequality of definedness (`unknown` before, a value after) in a spec that binds a name twice. I could not
   build a witness: `LET f[x \in Nat] == IF x = 0 THEN 1 ELSE (LET x == 2 IN 3) IN f[1]` is `3` before and after
   renaming by hand, and a module with such a `LET` is refused by `manyan-sem model` ("undefined: x, which f binds where
   ... has it already"). So the lemma is probably provable under what that check ensures (no name bound inside the
   scope of its own), but not as an unconditional equation; the proof must say that check, or prove the one-sided
   `ev e = .ok v → ev (uniq e) = .ok v`, which is all `model_*` use.
3. The theorems `model_*` (`Decide.lean`, `Report.lean`) take the module's own definitions (`kindsAt`, `modOk?`,
   `specOk?`, `reorder`, `substDefs`); `uniq` would be applied to each definition's body before `kindsAt`, and each
   theorem restated or wrapped for `uniqModule m`.

## A way around the evaluator lemma (not tried)
Run ref on the uniq'd definitions too, in the proof route only, and print `proved` only if the verdict equals
`manyan-sem model`'s on the original (a runtime check). Then the theorems are applied to the uniq'd module, whose
`ev` premises were checked on it, and `den_uniq` carries the semantics back to the original; no statement about
`ev (uniq e)` is needed. What it needs: `modSem (uniqModule m) = modSem m` from `den_uniq` over each definition
(`Spec/Module.lean`, `Instance.lean`'s `modSem` is trusted: only imported), and the transfer of each `model_*`
conclusion (`holds (M.sem ..)`, `tden`) from `m'` to `m`. Every report line's `claim` (`Report.lean`) has to
change; the decision to do it is the owner's: it makes the proof route run ref twice.

# tb-ptl: what is left (issue #1216)

## (b) `[]P => P` in a `BY PTL` step: not done, and not doable as asked

The rule `holds (M.op "[]" [p]) -> holds p` cannot be proved from `Model.Axioms`.
`Model.op` (`Ref/Spec/Den.lean`) has no case for `"[]"`: it falls to `| _, _ => M.default`, and
`default = Choice (fun _ => FALSE)`, which no axiom fixes (`chooseI` needs a witness; `choose_det` only
equates choices of equal predicates). So `holds (op "[]" [p])` is `holds default` for every `p`. In a model
that sends this one choice to `TRUE`, `p := FALSE` makes the rule false; with `p := FALSE` the rule itself
says `¬ holds default`, which no axiom gives either. (Proved: `box_open`, see #1249 below.)

The step `OGLiveness_15_qed` is stated at one moment: its claim `OGSpec => \E m \in Nat : Measure = m`
names `OGSpec`, so `hasTemporal` (Proof.lean) is false, and the theorem is `∀ s t, holds (den claim {s,t})`
with `OGSpec` unfolded to `M.op "[]" [..]` values. `tests/prove/PtlBox` is the minimal case (its `.lean`
holds the goal that is left). Closing it needs one of:

1. `Model.op` / `Model.prim` (Den.lean, trusted) giving `"[]"` a meaning at a moment. That changes the
   semantics, not a lemma; I did not touch it.
2. Reading a claim that names a temporal formula as a behavior property (`tden`, or `Ltl.Sat` of the
   formula `toLtl` writes), not as a moment. Then `[]P => P` is `law_tbox_now` (`Ref/Spec/Laws.lean`, proved)
   at the first moment, and the step is `∀ b, Sat (OGSpec) b -> holds (den Q (stepAt b 0))`. Nothing in
   Proof.lean emits a `tden` statement yet; `OGSpec` also has `[](\A n, o \in Node : WF_vars(..))`, which no
   statement form here writes. That is a new claim form of the generator and of its `_holds` bridge, not a rule.

## (a) done

`TypeCorrect_qed`, `Safe_qed`, `thm3_qed` were bare `sorry` because their `QED` unfolds `Spec` to `[Next]_counter`
while the cited steps say `[Next]_vars`, and `Safe_qed`/`thm3_qed` use a cited `TypeCorrect` (`Spec => []TypeOK`)
that `inv1Of` did not read. No trusted file is needed (`Spec/Induction.lean`, `Proof.lean`).

## #1249, round 3: `[]` at one moment, and whether the step can be read by behaviours

### 1. Where `"[]"` gets its meaning at a step

The operator is spelled `"[]"`, a plain `Expr.op`, and no trusted file gives it a value at one moment:

- `lean/Manyanlib/Ref/Spec/Den.lean:126`: `| o, es => fun m => M.op o (es.map (· m))`, the last case of `Model.prim`
  (lines 118-126), which has cases only for `'`, `UNCHANGED`, `[A]_`, `<<A>>_`, `ENABLED`, `\cdot`.
- `Den.lean:69`: `def op : String → List U → U`, whose cases (70-109) name `{}`, `IF`, `~`, `/\`, `=`, `\in`, `+`, `..` and
  the like, not `"[]"`.
- `Den.lean:110`: `| _, _ => M.default`: `"[]"` ends here.
- `Den.lean:51`: `def default : U := M.Choice fun _ => M.FALSE`.
- `Logic.lean`: `Choice`'s axioms are `chooseI` (needs a witness `P t = TRUE`, none for `fun _ => FALSE`) and
  `choose_det` (equates choices of pointwise-equivalent predicates): nothing fixes `default`.
- `Ref/Spec/Tla.lean` has no `"[]"`. The temporal meaning is in `Ref/Spec/Temporal.lean:229`,
  `| "[]", _, [a] => fun b => ∀ i, a fun k => b (i + k)`, of a behaviour (`tden`), not of a moment.

### 2. The argument holds: proved

`Spec.box_open` (`lean/Manyanlib/Ref/Spec/PtlBox.lean`, in `Audit.lean`, three axioms only): a model of
`Model.Axioms` where `holds (op "[]" [p])` is true and `holds p` is false (`p := FALSE`). It is the
`ZFModel.modelAt j` of `Spec/Models.lean` with `j := TRUE`. To get it, `Models.lean` (untrusted) now makes
`Choice` of a predicate nothing satisfies be `j`, the value already left open for `fapply` outside a domain
(`ZFModel.choice`); `choose_det` and `chooseI` still hold. Existing users take `modelAt empty`, whose
`default` is then `FALSE`. So `holds (op "[]" [p]) -> holds p` is not derivable from `Model.Axioms`, and neither
is its negation.

### 3. Can `OGLiveness_15_qed` be read as a claim about behaviours? Yes, in principle; not implemented

Today (`Proof.lean:2070-2085`) a step gets a behaviour statement only if its claim matches `invShape`,
`liveShape`, `evShape` or `refShape`; else `if hasTemporal g.claim then none`, else the moment statement
`∀ s t, holds (den claim {cur := s, nxt := t})`. `hasTemporal` (`Proof.lean:537`) is syntactic, before any
unfolding: the claim `OGSpec => \E m \in Nat : Measure = m` names `OGSpec`, so it passes as non-temporal, and
`unfold_defs` then turns `OGSpec` into `M.op "[]" [..]`, i.e. `default` (section 2). `toLtl` reads the same
claim the other way: it unfolds `OGSpec` in the checker's definitions and writes `Ltl` (`[]x` is `ltlBox`,
`Spec/ToLtl.lean:83`), where `box_sat` (`Spec/Liveness.lean:169`) gives `∀ k, holds (P (stepAt b k))`.
There `[]P => P` is `k := 0` (`law_tbox_now`, `Spec/Laws.lean:413`, is the `tden` form).

The change, not done: a fifth shape in that `match`, for a claim `T => Q` with `T` temporal after unfolding
and `Q` not, stated `∀ b, (toLtl T).Sat (stepI M) b → M.holds (den Q (stepAt b 0))` and proved by `box_sat` at `0`
for the `[]` conjuncts of `T` (`Q` then follows from the state facts as `tla` does today). Its bridge is a
`_spec`-style theorem, not `_holds` (`Proof.lean:2240`), which is moment-only. Open: how a later step that cites
`OGLiveness_15` takes it, because its `h_.. : ∀ s t, ..` hypothesis is the moment form; the citing steps need
the behaviour form too. `CRDT_proof` is not in this checkout, so I did not run it. No trusted file changes.

# sem8-d, evaluator half (carried back by `den_uniq`, no `ev` lemma)

`KindsScopeSame`, `KindsScopeReach` and `KindsScopeClaims B` are `proved` (`tests/ref/proofs.out`). No line is printed
because two runs agree: the line is `claim` of two theorems of `Ref/Spec/UniqModule.lean`
(`model_invariant_holds_uniq`, `model_invariant_violated_uniq`), whose premises are checked on `Module.uniq m`
(each definition's `LET`s named by the definition and where they stand): `mkWorld`, `mkModel`, `fragmentOf?` and
`invOk?` of it, and `laterOk?` of both modules' definitions.
- The step back needs no statement about `ev`. The theorems of `Decide.lean` end in `M.sem κ defs e` and the model's
  `init`/`box`/`constraints`: `den`. `sem_uniq` (`DefsUniq` defs' defs, both `laterOk?`) says `M.sem κ defs' e = M.sem κ defs e`:
  `scopeRec_flat` on both, then `scopeOf` by induction, each body by `den_uniq` (`UniqOf.den`; `opOf` by `funext`).
  `substDefs`, `++` and `reorder` keep `DefsUniq`. `mkModel_nospec`: with `INIT`/`NEXT` the model's formulas are names
  and `<<vars>>`, the same for both modules, so `modelInit`/`modelStep`/`specSys` agree.
- Not carried back, and said in `lean/README.md`: the verdict `r` (`md'.check = .ok r`) is the renamed module's, and the
  constants' values `Γ` are `constsOf w'.defs` of its world, not of the module as written. `ev` on `uniq e` against
  `ev` on `e` (the lemma in "Not done" above) would give both; nothing here proves it, and no `ev` is compared.
  Not done: assumptions, deadlock, properties (their theorems take `md.c`/`toLtl`), `SPECIFICATION` (`toLtl` of the
  bodies' unfolding is a statement about `ev`), recursive operators (`laterOk?` fails, `scopeRec` is a knot).
- Mutants (`tests/ref_mutants.py`): LETs named from one place for every definition (`KindsScopeClaims B` back to
  `not proved`), and the route not run.
