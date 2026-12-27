---- MODULE infinite_fold_left ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, SequencesExt
ASSUME PrintT(FoldLeft(LAMBDA a, b : a + b, 0, [x \in Nat |-> x]))
====
