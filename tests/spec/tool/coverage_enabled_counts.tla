---- MODULE coverage_enabled_counts ----
\* Under ENABLED TLC counts a conjunct each time it is evaluated, not each
\* step through it, and prints its assignments, never counted (#1579).
\* options: -coverage 1
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \E n \in 1..2 :
          \E m \in 1..3 :
             /\ x < n + m
             /\ \E d \in 1..2 : /\ x' = d
                                /\ y' = m
Inv == ENABLED Next
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
