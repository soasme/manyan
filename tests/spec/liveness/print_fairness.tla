---- MODULE print_fairness ----
\* TLC evaluates WF_l(A)'s ENABLED <<A>>_l and <<A>>_l on each step as it
\* expands each state, so A prints for them too, four times for each step.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 2 /\ l' = l + 1 /\ PrintT(<<"A", l, l'>>)
Spec == Init /\ [][A]_l /\ WF_l(A)
P == <>(l = 2)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
