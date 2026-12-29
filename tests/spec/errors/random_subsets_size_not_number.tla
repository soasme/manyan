---- MODULE random_subsets_size_not_number ----
\* RandomSetOfSubsets' size is no number.
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == RandomSetOfSubsets(1, "a", {x}) = {}
====
INIT Init
NEXT Next
INVARIANT Inv
