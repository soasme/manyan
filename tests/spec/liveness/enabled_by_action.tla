---- MODULE enabled_by_action ----
\* ENABLED of an action whose step another action takes too (specs/enabled-edges): the state graph keeps one
\* action for the step, but both are enabled at 0.
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 0 /\ x' = 1
C == x = 1 /\ x' = 2
Next == A \/ B \/ C
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Both == <>(x = 0 /\ ENABLED A /\ ENABLED B)
====
SPECIFICATION Spec
PROPERTY Both
CHECK_DEADLOCK FALSE
