---- MODULE lower_filter_subset ----
\* sols's layout is a subset of the filter's base, [1..2 -> 1..3], the
\* filter never enumerated.
\* lowered: none given up
EXTENDS Naturals
VARIABLES sols, n
Sols == {f \in [1 .. 2 -> 1 .. 3] : f[1] # f[2]}
Init == sols = {} /\ n = 0
Next == \E f \in Sols : f \notin sols /\ sols' = sols \cup {f} /\ n' = n + 1
TypeOK == sols \subseteq Sols /\ n \in 0 .. 6
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
