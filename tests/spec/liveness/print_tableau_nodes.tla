---- MODULE print_tableau_nodes ----
\* Each tableau node's literals print on each successor, the initial
\* state's for each initial node.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 3 /\ l' = l + 1
Spec == Init /\ [][A]_l
P == [](PrintT(<<"P", l>>) /\ l <= 3 => [](l >= 0))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
