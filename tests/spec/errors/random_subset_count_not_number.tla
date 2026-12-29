---- MODULE random_subset_count_not_number ----
\* RandomSubset's count is no number.
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == RandomSubset("a", {x}) = {}
====
INIT Init
NEXT Next
INVARIANT Inv
