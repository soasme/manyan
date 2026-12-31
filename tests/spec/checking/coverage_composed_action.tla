---- MODULE coverage_composed_action ----
\* options: -coverage 1 -Dtlc2.tool.impl.Tool.cdot=true
\* A \cdot B: the states of A are not the action's, and a conjunct before the
\* composition is counted each time it is evaluated
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A(n) == x' = x + n
Next == /\ x < 3
        /\ A(1) \cdot A(1)
        /\ UNCHANGED y
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
