---- MODULE print_enabled ----
\* ENABLED A in a property evaluates A, which prints, on each state TLC
\* expands, and on the initial state.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 0
A == l < 2 /\ l' = l + 1 /\ PrintT(<<"A", l>>)
Spec == Init /\ [][A]_l
P == [](ENABLED A \/ l = 2)
Q == <>(l = 2)
====
SPECIFICATION Spec
PROPERTY P Q
CHECK_DEADLOCK FALSE
