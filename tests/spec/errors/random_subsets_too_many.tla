---- MODULE random_subsets_too_many ----
\* RandomSetOfSubsets asked for more subsets than the set has.
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == RandomSetOfSubsets(x + 9, 1, {1, 2}) = {}
====
INIT Init
NEXT Next
INVARIANT Inv
