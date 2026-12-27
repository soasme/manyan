---- MODULE infinite_is_prefix ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, SequencesExt
ASSUME PrintT(IsPrefix([x \in Nat |-> x], <<1>>))
====
