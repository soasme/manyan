---- MODULE print_tableau_cut ----
\* Where the graph of the first property meets a finite counterexample,
\* TLC stops: the second property's conditions print no more for that
\* state, nor anything after it.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 1
A == l < 6 /\ l' = l + 1 /\ PrintT(<<"A", l>>)
B == l = 6 /\ l' = 1 /\ PrintT(<<"B", l>>)
Spec == Init /\ [][A \/ B]_l
Q == [](l >= 3 => [](l < 5))
P == [](PrintT(<<"P", l>>) /\ l <= 9 => [](l > 0))
====
SPECIFICATION Spec
PROPERTY Q P
CHECK_DEADLOCK FALSE
