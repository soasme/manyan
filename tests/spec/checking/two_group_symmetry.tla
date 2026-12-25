---- MODULE two_group_symmetry ----
\* The group of a union of two sets of permutations, found from the few of
\* them that generate it. (soasme/manyan#411)
EXTENDS Naturals, TLC
CONSTANTS Hammers, Saws
VARIABLES tool, uses
Swaps == Permutations(Saws) \cup Permutations(Hammers)
Init == tool \in Hammers /\ uses = 0
Next == /\ uses < 2
        /\ uses' = uses + 1
        /\ tool' \in Saws \cup Hammers
====
CONSTANT Hammers = {h1, h2, h3, h4, h5, h6}
CONSTANT Saws = {s1, s2, s3, s4}
SYMMETRY Swaps
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
