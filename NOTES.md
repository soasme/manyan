# tb-ptl: what is left (issue #1216)

## (b) `[]P => P` in a `BY PTL` step: not done, and not doable as asked

The rule `holds (M.op "[]" [p]) -> holds p` cannot be proved from `Model.Axioms`.
`Model.op` (`Ref/Spec/Den.lean`) has no case for `"[]"`: it falls to `| _, _ => M.default`, and
`default = Choice (fun _ => FALSE)`, which no axiom fixes (`chooseI` needs a witness; `choose_det` only
equates choices of equal predicates). So `holds (op "[]" [p])` is `holds default` for every `p`. In a model
that sends this one choice to `TRUE`, `p := FALSE` makes the rule false; with `p := FALSE` the rule itself
says `¬ holds default`, which no axiom gives either. (This is an argument, not a Lean proof of the
counter-model.)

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
