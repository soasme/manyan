# sem8-c: strong recursion (step 1 of 2, issue #184) done; MutualFcn (step 2) next

Step 1 landed: `f[x \in Nat] == IF x < c THEN a ELSE b` (c a literal), `f` not in `a`, in `b` only as `f[x - j]`,
`1 <= j <= c`; `IF x = 0` is `c = 1`. `Card.lean`: `natRecK_fix` (`natRec_fix` is its `c = 1` case). `Local.lean`:
`PredOnly f x k` (`k : Nat`, `k = 0`: no calls). `Fragment.lean`: `NatGuard`, `PredAgree`/`den_pred_app`/`natRec_rep`
at `x - j`. `Decide.lean`: `natGuard?`, `natBody?`. `Sem.lean`: `Expr.byPred` reads the same shape, so ref keeps the
function unevaluated. Case: `tests/ref/Fib` (proved), `FibBad{Zero,Far,Guard}` (unknown / not of the fragment).

Known narrowing: `Core.recfcnSet` (a recursive function over a `SetE` that is not a `Core` set) needs `byPred = false`;
a body of the new shape now has it true, so such a definition over a non-`Core` set expression leaves the fragment
(over an enumerated `Core` set nothing changed). No `tests/ref` case moved.

## Step 2, MutualFcn (`fact1[n] == fact[n]`, `fact[n] == IF n = 0 THEN 1 ELSE n * fact1[n-1]`)

Not started. The exact next step: a `NatMutOk` for a group `f_1..f_m`, each `f_i[x \in Nat] == IF guard THEN a_i ELSE b_i`,
`b_i` applying `f_j` at `x` only for `j < i` and at `x - j` (`1 <= j <= c`) for any `j`; the fixpoint
`natMutK_fix` over `List (Nat -> U)` by induction on `(n, i)` lexicographically beside `natRecK_fix` (`Card.lean`);
`spanOk?` (Decide.lean) accepting the cycle only through such functions. Then `MutualFcn`'s line of
`tests/ref/proofs.out` moves from `not proved: fact1, which mentions fact defined after it ...` to proved.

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
