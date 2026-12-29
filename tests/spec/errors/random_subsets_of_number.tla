---- MODULE random_subsets_of_number ----
\* RandomSetOfSubsets of a number.
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == RandomSetOfSubsets(1, 1, x) = {}
====
INIT Init
NEXT Next
INVARIANT Inv
