---- MODULE coverage_stored_set_read ----
\* options: -coverage 1
\* A set read back from a state still costs, at the {...} that made it, what
\* it is enumerated for
EXTENDS Naturals
VARIABLES x, S, T
Init == x = 0 /\ S = {1, 2} /\ T = {x + 1, 5}
Next == /\ \E n \in S : x' = n
        /\ \A m \in T : m > 0
        /\ UNCHANGED <<S, T>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
