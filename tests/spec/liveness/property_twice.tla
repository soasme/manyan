---- MODULE property_twice ----
\* A property the configuration names twice, and one defined as another, are
\* each evaluated, as TLC does (#1052).
EXTENDS TLC, Naturals
VARIABLE x
Spec == x = 0 /\ [][x < 1 /\ x' = x + 1]_x /\ WF_x(x < 1 /\ x' = x + 1)
P == <>(PrintT(<<"P", x>>) /\ x >= 1)
Q == P
====
SPECIFICATION Spec
PROPERTY P P Q
CHECK_DEADLOCK FALSE
