---- MODULE max_set_size_invariant ----
\* Past -maxSetSize in an invariant: the union of two intervals, which TLC
\* builds of the elements of both, the shared twice.
\* options: -maxSetSize 100
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 1 \/ (1..60) \cup (41..101) # {}
====
INIT Init
NEXT Next
INVARIANT Inv
