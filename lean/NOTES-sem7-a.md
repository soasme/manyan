# sem7-a (setops-in-value): where it stands

Done: `\in Seq(B)` of a tuple, record or function of set expressions (`PartMemE.seqCore`, `PartMemE.seqSubset`):
`FragPartFun` `OutsideSeq` not proved -> proved as written. 657 -> 658 of 731 definite claims.

Not done, in the order the next run should take them:

1. `FragPartCap` `OutsideCapFun` (`<<SUBSET {n}>> \notin {<<{}>>} \cap [{1} -> SUBSET {1, 2}]`). Ref's `\cap` of an
   enumerated `.set x` with a lazy `[A -> B]` is `mkSet (x.filterM (c.mem · b))` (`strict2_cap`, first arm), an
   enumerated set. `mkSet_filter_partsRep` (PartMem.lean) asks `r₂ : PartsRep .. o₂ X₂` only to get
   `mem2 : PartRep u Y -> mem u (.set o₂) = ok t' -> (holds (mem Y X₂) <-> t' = true)`.
   Statement to take instead: that `mem2` for an arbitrary `v₂` (a `PartMemRep` gives it at once: `PartMemRep.rep`),
   and `hp`'s `.set o₂` become `v₂`. Then a new `PartMemE` constructor
   `capFun : PartSetE a -> PartFunE b -> PartMemE (a \cap b)` (and `minus`), its case in `partMem_rep`, `partMem?`,
   `den_pred_partMem`, `const_den_partMem`. `PartFunE` is `funCore | funSubset | seqCore | seqSubset` split out of
   `PartMemE` (not done: it rewrites those four constructors' uses, and a rebuild of Correct/Decide is ~25 min).
   Making `PartSetE` mutual with `PartMemE` instead makes `partSet_rep` and `partMem_rep` mutually recursive.
2. A set expression as an element of a set literal (`{SUBSET {n}} = {{{}, {n}}}`, `{[{1} -> {n}]} = ...`, `{[a : {n}]} = ...`,
   `{{1} \X {2}} = ...`): `Core` has no `.op "{}"` with `SetE` elements. Ref's value is `.set [v]` with `v` a set
   it may keep unevaluated; `SetRep` can say it but `Rep` (the result of `Core`) cannot, so the result is no `Rep`.
   It needs a `Core`-level sibling like `PartE.tuple`: `PartE.setLit : (∀ b ∈ bs, SetE b) -> PartE (.op "{}" bs)`
   is wrong (`PartE` is a function ref writes out, `=` and `\in` ask of it by `PartRep`); the element of a set is
   a `SetRep` value, so the set itself needs a `PartsRep`-like `SetsRep` (a `.set` of `SetRep`s standing for
   a set of sets) and `=`/`\in` of it (`mem`, `eq` of two such: `SetRep.eq` does not exist: `=` of two lazy sets
   is `apart` in ref, so the answer is open unless both are enumerated). That is the first lemma missing:
   `setsRep_eq : SetsRep o1 X1 -> SetsRep o2 X2 -> strict2 "=" (.set o1) (.set o2) = ok b -> (b = true <-> X1 = X2)`.
   Its statement needs `eq` on `SetRep` values pairwise; `PartRep.eq` (PartRep.lean) is the model for it.

Cloud checks run: lake build manyan-sem Manyanlib.Ref.Audit, leanchecker Manyanlib.Ref.Audit (exit 0), the
`proofs.out`, `trace-proofs.out`, `exprs.proofs.out`, `exprs.out` diffs of `make test-sem` (only `OutsideSeq`
changed). Not run: the rest of `make test-sem` (TLC jar), `mutants-sem` (it mutates Ref/Sem.lean, not touched),
`fuzz-sem`, `fuzz-model`.
