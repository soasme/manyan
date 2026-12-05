---- MODULE print_tableau_consistency ----
\* TLC tests a tableau node's literals on each successor and the state
\* itself as it expands each state, in the order its table holds them.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 3 /\ l' \in {l + 1, l + 2}
Spec == Init /\ [][A]_l /\ WF_l(A)
P == <>(PrintT(<<"P", l>>) /\ l >= 3)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
