---- MODULE coverage_set_stopped ----
\* options: -coverage 1
\* A set x' \in {...} costs TLC its elements only up to the one whose
\* step stops the search
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x' \in {x + 1, x + 2, x + 3}
        /\ y' \in {y + 1, y + 2, y + 3, y + 4}
Inv == y # 2
====
INIT Init
NEXT Next
INVARIANT Inv
