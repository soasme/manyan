---- MODULE cm_strict_fold_bag ----
\* semantics: FoldBag by its definition, which applies op to base once
\* more than TLC's override (cm_strict_fold_bag_tlc) (#1270).
\* options: -strict
EXTENDS Integers, BagsExt, TLC
ASSUME PrintT(FoldBag(LAMBDA a, b : 10 * a + b, 7, 2 :> 3))
====
