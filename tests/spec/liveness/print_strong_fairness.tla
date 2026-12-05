---- MODULE print_strong_fairness ----
\* SF_l(A) and WF_l(B), evaluated on each step and state as TLC expands
\* each state, with the property's []<> condition.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 2 /\ l' = l + 1 /\ PrintT(<<"A", l, l'>>)
B == l = 2 /\ l' = 0 /\ PrintT(<<"B", l>>)
Spec == Init /\ [][A \/ B]_l /\ SF_l(A) /\ WF_l(B)
P == []<>(PrintT(<<"P", l>>) /\ l = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
