---- MODULE invariant ----
\* options: -tool
\* An invariant violated: the error, then each state of the behavior as
\* a message of class state.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = x + 1 /\ y' = y
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
