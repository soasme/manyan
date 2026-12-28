\* options: -strict
\* semantics: -strict adds what the INSTANCE's mapping gives where a refinement fails (#155).
---- MODULE refinement_initial ----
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
