---- MODULE coverage_applied_function ----
\* options: -coverage 1
\* A function that is only applied costs nothing for its domain
EXTENDS Naturals
VARIABLE x
F(P) == [i \in {1, 2} |-> i = P]
G == [i \in {1} |-> x = 0]
Init == x = 0
Next == /\ F(1)[1]
        /\ G[1]
        /\ [i \in {1} |-> x = 0][1]
        /\ [F(x) EXCEPT ![1] = TRUE][1]
        /\ x' = x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
