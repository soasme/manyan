---- MODULE lower_mixed_error ----
\* The engine's Pick fails at x = 2, after Inc and before Bump: the error is the
\* engine's, the successors of Inc before it, none of Bump's.
\* lowered: mixed
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Inc == x < 3 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Pick == y' \in {0, 1 \div (2 - x)} /\ UNCHANGED <<x, z>>
Bump == z < 2 /\ z' = z + 1 /\ UNCHANGED <<x, y>>
Next == Inc \/ Pick \/ Bump
TypeOK == x \in 0 .. 3 /\ y \in 0 .. 2 /\ z \in 0 .. 2
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
