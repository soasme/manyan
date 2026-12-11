---- MODULE invariant_leaves ----
\* An invariant's conjunct that reads a variable through a definition the
\* configuration replaces: checked again on a step that changes it.
EXTENDS Naturals
VARIABLES x, y
Get == 0
GetY == y
Inv == /\ x \in 0..3
       /\ Get < 2
Init == x = 0 /\ y = 0
Next == \/ x' = (x + 1) % 4 /\ UNCHANGED y
        \/ y < 3 /\ y' = y + 1 /\ UNCHANGED x
====
CONSTANT Get <- GetY
INIT Init
NEXT Next
INVARIANT Inv
