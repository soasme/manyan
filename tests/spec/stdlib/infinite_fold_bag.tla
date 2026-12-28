---- MODULE infinite_fold_bag ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, BagsExt
ASSUME PrintT(FoldBag(LAMBDA a, b : a + b, 0, [x \in Nat |-> x]))
====
