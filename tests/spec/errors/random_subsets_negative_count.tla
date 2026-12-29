---- MODULE random_subsets_negative_count ----
\* RandomSetOfSubsets' count is negative.
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == RandomSetOfSubsets(x - 1, 1, {1}) = {}
====
INIT Init
NEXT Next
INVARIANT Inv
