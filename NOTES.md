# tb-ptl notes (issue #1216)

## Done

* `TypeCorrect_qed` was a bare `sorry` because `inv1Of` compared the cited step `TypeOK /\ [Next]_vars => TypeOK'`
  with the goal `[Next]_counter` (Spec says `counter`, the step says `vars`, `DEF vars` cites both). It matched on
  syntax; now it also matches with the `DEF`'d names unfolded and proves the step through `tla [lookup_vars ...]`.
  Pin: `InvVars` (+ `InvVarsBad`).
* `Safe_qed`: `Init => Safety`, `TypeOK /\ Safety /\ [Next]_vars => Safety'` and the cited `Spec => []TypeOK`. New
  `inv_side_den` (Spec/Induction.lean, untrusted): INV1 with a side invariant `[]J`. Pin: `InvSide` (+ `InvSideBad`).
* `OGLiveness_15_qed`: new shape `S => q` with `q` a state formula and `S` having a `[]P`, `P => q` cited: stated
  as `[]P` satisfied by `b` implies `q` at its first step; `now_of_box` (Spec/Liveness.lean) closes it.
  Pin: `PtlBox` (+ `PtlBoxBad`).

CRDT_proof: open steps 30 before, 27 after (TypeCorrect_qed, Safe_qed, OGLiveness_15_qed closed); compile 14:44, 2.6 GiB.

## Not done

* `holds (op "[]" [p]) -> holds p` was not added, because it is not provable. `Model.op` (Spec/Den.lean) gives every
  operator it does not list, `[]` included, the value `M.default`, which no axiom constrains: a model with
  `default = TRUE` and a false `p` refutes it. A claim read flat (`den`) cannot use `[]P`; it has to be stated of
  a behavior, as `now_of_box` does. No trusted file is needed for this.
* `thm3_qed` (`Spec => [][Monotonic]_counter`, from `[]TypeOK` and `TypeOK /\ [Next]_vars => [Monotonic]_vars`)
  stays a bare `sorry`. The conclusion is `[][A]_w`, a shape no `shapeOf` reads (no `Live`, so no `_holds`/`_spec`
  for `thm3`). It needs a shape `Init /\ [][N]_v => [][A]_w` with a side `[]J`, and its `toLtl` statement.
* A claim whose temporal definition is used flat (`OGSpec => q` before this change) is read with `[]` as the opaque
  `M.default`; only the shape above gives it a temporal meaning. Other such claims are still flat.
