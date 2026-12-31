---- MODULE enabled_constraint ----
\* ENABLED ignores the constraints (specs/enabled-edges): at 1 the step to 2 is cut, and Next is enabled.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Within == x < 2
Always == <>(x = 1 /\ ENABLED Next) /\ <>(x = 1 /\ ENABLED <<Next>>_x)
====
SPECIFICATION Spec
CONSTRAINT Within
PROPERTY Always
CHECK_DEADLOCK FALSE
