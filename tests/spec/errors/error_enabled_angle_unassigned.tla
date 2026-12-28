---- MODULE error_enabled_angle_unassigned ----
\* ENABLED <<A>>_v with a v the action leaves unassigned lists v's position once.
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ y' = y
        \/ x = 2 /\ x' = 0 /\ y' = (y + 1) % 2
Spec == Init /\ [][Next]_<<x,y>>
Aq == x < 2 /\ x' = x + 1
Inv == ENABLED <<Aq>>_y
====
SPECIFICATION Spec
INVARIANT Inv
