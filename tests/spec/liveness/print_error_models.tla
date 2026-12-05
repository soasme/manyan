---- MODULE print_error_models ----
\* Without a tableau TLC evaluates each property's conditions on each
\* state as it expands it, each order of solution in turn.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 2 /\ l' = l + 1
Spec == Init /\ [][A]_l /\ WF_l(A)
P == <>(PrintT(<<"P", l>>) /\ l = 2)
Q == []<>(PrintT(<<"Q", l>>) /\ l = 2)
====
SPECIFICATION Spec
PROPERTY P Q
CHECK_DEADLOCK FALSE
