---- MODULE member_product_nontuple ----
\* S \X T tests a function of numbers and a record, not tuples, by its parts.
EXTENDS Naturals, TLC
ASSUME (3 :> 1) \notin (1..2) \X (1..2)
ASSUME [a |-> 1] \in (1..2) \X (1..2)
====
