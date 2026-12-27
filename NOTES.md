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

## #1249, round 4: the claim `T => Q`, read of every behavior (`tb-ptl-behav`)

Round 3's sketch (section 3 above), built: `Proof.lean`'s `behavShape` is a fifth shape, after INV1, liveness,
`<>` and refinement. No trusted file changes; no Spec file changes either (`box_sat` was enough).

- A claim `T => Q`, `T` temporal once its names are unfolded (`temporalDeep`) and `Q` not, is stated
  `∀ b, (premise).Sat (stepI M) b → ... → M.holds (den Q (stepAt b 0))`. A premise is a conjunct `[]P` of `T` (`ltlBox`)
  or a state predicate of it (`Ltl.atom`), as `toLtl` writes `OGSpec`'s. The proof is `box_sat` at `k = 0`, then
  the step's usual `tla` on that moment (`generalize b 0 = s`, `b 1 = t`) with the moment facts it cites.
- A conjunct that is not `[]P` (`WF_`, `<>`, a `[]` over them: `OGSpec`'s third) is not a premise. The claim is
  the stronger for it, so it implies `T => Q`; it is not a premise nothing checks. A step citing a claim of this
  shape takes its behavior form (`h_f : ∀ b, ...`) and applies it where its own premises include the cited ones; no
  step of one moment cites it (`behav` filters them out of every moment-fact path).
- Not done: a theorem whose own claim is this shape. It has no `<Thm>_holds`, which would need `toLtl`'s bridge
  (`<Thm>_spec`'s `sat_of_writes`) for `T => Q`, whose right side is no `Ltl`. Hence a step equal to the theorem's
  claim stays read of one moment: `tests/prove/PtlBox` (`Stays_11`) stays open, as pinned. `PtlBehav` has the same
  claims one level down (`Done == Spec => <>(x = 0)`), proved; `PtlBehavBad` has `Spec => x = 1`, open.
- `CRDT_proof` (TLAPS-Bench at 0f56adfc, `scripts/install_proof_libraries.py`): open steps 27 -> 26.
  `OGLiveness_15_qed` is proved (its `OGLiveness_15_2` was already). Compile of the file: 24m37s before, 24m55s
  after, two at once on 4 cores. The other 26 open steps are the same as before.

## #1269, round 5: the bridge of a behavior step is not built; the step is open (`tb-ptl-behav`)

Asked: a lemma that the statement `∀ b, (premises).Sat (stepI M) b → M.holds (den Q (stepAt b 0))` implies the TLA step
`T => Q` under `tden`, cited by the generator. Not built. No trusted file needs a change; the work is this:

- INV1, liveness and refinement reach `tden` in two parts. `<Thm>_spec` is `∃ f, toLtl .. = .ok f ∧ ∀ b, f.Sat ..`, by
  `sat_of_writes` from a `Writes` term of the claim (`writesProof`, `specProof`); `toLtl_tsem` (`TemporalRun.lean`,
  needs `tsemOk?` of the module) then gives `tsem`. A `Writes` term needs `calm_world`, the constants' `Γ`, the
  sets a `\A` ranges over and `Assumed`, all written once per theorem (`Proof.lean` from `toLtlWorld`), and it
  is built for one `Live` (`Init`, `[][N]_v`, fairness) only.
- A behavior step has any `T`. `OGSpec`'s third conjunct, `[](\A n, o \in Node : WF_vars(Gossip(n,o)))`, is a `[]`
  of a temporal formula: `writes_box` needs a body that is not temporal, and no `Writes` lemma covers `[]` of `WF_`
  under a `\A`. Reading `T` by `tden` directly needs a `WScope` of the module (`tscopeOf_wscope`, from `ModOk`) to
  unfold `OGSpec`, which no generated file builds for a step.
- So the generator writes a behavior step's statement and leaves it open (`behavBridged := false`); `closedTerm`
  refuses a step that cites it, so no `<Thm>_steps`, `<Thm>_holds` or `<Thm>_spec` rests on it. The prologue
  that proved it (round 4) stays, for the day the bridge is: set `behavBridged` and the same text is the proof.
- `PtlBehav`, `PtlBehavBad`: their behavior steps are now open. `CRDT_proof`: open steps 27 again;
  `OGLiveness_15_qed` is open.
- Left: `writes_box` of a temporal body, a `Writes` term for any `T` (all of the above, per step), and the world
  those need, written per module for steps, not per theorem; or `tden` of `T`, through a `WScope`.
