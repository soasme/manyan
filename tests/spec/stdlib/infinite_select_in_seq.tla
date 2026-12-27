---- MODULE infinite_select_in_seq ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, SequencesExt
ASSUME PrintT(SelectInSeq([x \in Nat |-> x], LAMBDA v : TRUE))
====
