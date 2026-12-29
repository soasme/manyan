---- MODULE coverage_enabled_assigned ----
\* options: -coverage 1
\* ENABLED counts no assignment to a primed variable and no comparison with
\* one already assigned, only what it evaluates, each time it gets there.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED y
           /\ (ENABLED (x' = x /\ x' = x + 1 /\ y' = y) \/ TRUE)
           /\ (ENABLED (x < 9 /\ UNCHANGED <<x, y>>) \/ TRUE)
Compared == ENABLED (y' = y /\ (x' = x + 1 \/ UNCHANGED y) /\ x' = x) \/ TRUE
Kept == ENABLED (x < 9 /\ UNCHANGED <<x, y>> /\ x' = x) \/ TRUE
====
INIT Init
NEXT Next
INVARIANT Compared
INVARIANT Kept
CHECK_DEADLOCK FALSE
