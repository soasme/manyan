---- MODULE instance_operator_before_in ----
\* An infix operator symbol substituted by a LET's INSTANCE, before IN. (#820)
EXTENDS Naturals, TLC
ASSUME LET I == INSTANCE Sub WITH Op <- + IN PrintT(I!T)
ASSUME LET J == INSTANCE Sub WITH Op <- < IN PrintT(J!T)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
