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

## Row 40: `-+->` with a `CASE` on the right, a vacuous left side, atoms with no value

- `(Init /\ [][Next]_x) -+-> (CASE x = 0 -> []TRUE [] OTHER -> []TRUE)` was out of the proofs because
  `Report.lean`'s `F -+-> G` route (`viaG`, `model_whilePlus_of_property`) read `G` with `toLtl`'s default `Calm.never`,
  which refuses a `CASE` whose guards are not constants; a plain property reads it with `Calm.assumed` and the search's
  `Graph.settledAt` (`property_holds_model`). `property_tsem_model` (`Spec/OpenRun.lean`) now does that for `-+->`:
  `G` holds of every behavior, each `CASE` guard settled at each step of the run, and `model_whilePlus_of_property` and
  `model_tWhile_of_property` take its formula with `Calm.assumed` (`toLtl_mono`). `tests/ref/ArrowCase`: `Total`, `Arms`
  proved, `Gap` (no `OTHER`, the value is open at `x = 1`) unknown and not proved. No trusted file changed.
- `OpenArrow`'s `Vac` (`No -+-> x = 5`, `No == x = 0 /\ x = 1`) is not done. `F` has no behavior, so `F -+-> G` holds in
  every model (§16.2.4: `F` is true of the empty prefix iff some behavior satisfies it), yet `While.check` needs `G`'s
  initial atoms at the initial states for that prefix (`Closed.initial`). Missing: `While` must know `F` is
  unsatisfiable, i.e. a lemma `¬ ∃ b, M.tsem κ defs f b` in every model of `Model.Axioms` for an `F` whose initial atom
  is false at no state at all (here `x = 0 /\ x = 1`: `numeral_inj`, `holds_eq`, `holds_conj`, and the scope lookups
  that make `x` a free name); ref can only evaluate an atom at its own reachable states, which cannot say it. It is the
  known gap "an `F` no state satisfies" of `lean/README.md`.
- `OpenArrow`'s `NoValF` and `NoValG` cannot be proved: they hold in some models and fail in others. `Partly` is
  `[](x < 2 \/ <<>>[1] = x)`; `<<>>[1]` is a value the axioms leave open, so at `x = 2` `Partly` is true in a model where
  it is `2` and false where it is not (`ZFModel.modelAt j`, `j := 2` against `j := TRUE`). Then `NoValF`'s `F` is true of the
  behavior `0,1,2,0..` in the first (and `G` fails at `2 -> 0`: violated) and false at every prefix through `x = 2`
  in the second (holds); `NoValG`'s `G` is true or false of the prefix `0,1,2` likewise. `unknown` is the only answer
  right in every model, so these lines stay "not proved"; only their reason, "the temporal operator -+->", is not the reason.
