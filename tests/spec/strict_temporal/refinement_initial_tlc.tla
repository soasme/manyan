---- MODULE refinement_initial_tlc ----
EXTENDS Naturals, Sequences
VARIABLE n
A == INSTANCE Abs WITH x <- n, q <- [i \in 1..n |-> i - 1]
Init == n = 1
Next == n < 3 /\ n' \in {n + 1, n + 2}
Refines == A!Spec
====
INIT Init
NEXT Next
PROPERTY Refines
CHECK_DEADLOCK FALSE
