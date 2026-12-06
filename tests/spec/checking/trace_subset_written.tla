---- MODULE trace_subset_written ----
\* A state holds SUBSET S as TLC made it, printed as written, the first
\* state of a behavior and its last too.
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = SUBSET (1..8) /\ y = [i \in 1..2 |-> SUBSET (1..7)]
Next == x' = x /\ y' = [y EXCEPT ![1] = SUBSET (1..2)]
Inv == y[1] = SUBSET (1..7)
====
INIT Init
NEXT Next
INVARIANT Inv
