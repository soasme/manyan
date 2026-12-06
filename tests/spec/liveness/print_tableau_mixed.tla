---- MODULE print_tableau_mixed ----
\* Under fairness, with properties with a tableau and without: TLC
\* evaluates each order of solution in turn as it expands each state, its
\* graph's successors generated again, action by action, before the next.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 2 /\ l' = l + 1 /\ PrintT(<<"A", l>>)
B == l = 2 /\ l' = 0 /\ PrintT(<<"B", l>>)
Spec == Init /\ [][A \/ B]_l /\ WF_l(A \/ B)
P == (PrintT(<<"P", l>>) /\ l = 1) ~> (PrintT(<<"Q", l>>) /\ l = 2)
R == []<>(PrintT(<<"R", l>>) /\ l = 0)
S == [](l <= 3 => [](PrintT(<<"S", l>>) /\ l >= 0))
====
SPECIFICATION Spec
PROPERTY P R S
CHECK_DEADLOCK FALSE
