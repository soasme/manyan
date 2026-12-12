---- MODULE init_filter_slices ----
\* Init drawn from a filter, as many processes compute it in slices: its
\* states in TLC's order, the first that violates the invariant the one
\* TLC finds first.
EXTENDS Naturals
VARIABLE x, y
Sorted == {s \in [1..3 -> 1..4] : s[1] =< s[2] /\ s[2] =< s[3]}
Init == x \in Sorted /\ y \in 1..3
Next == UNCHANGED <<x, y>>
Inv == x[3] + y < 6
====
INIT Init
NEXT Next
INVARIANT Inv
