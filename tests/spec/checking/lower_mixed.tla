---- MODULE lower_mixed ----
\* y' \in S does not lower: the engine runs Pick from the state decoded, between
\* two actions that run as code, and the successors come in the engine's order.
\* lowered: mixed
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Inc == x < 3 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Pick == y' \in {0, 1, 2} /\ UNCHANGED <<x, z>>
Bump == z < 2 /\ z' = z + 1 /\ UNCHANGED <<x, y>>
Next == Inc \/ Pick \/ Bump
TypeOK == x \in 0 .. 3 /\ y \in 0 .. 2 /\ z \in 0 .. 2
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
