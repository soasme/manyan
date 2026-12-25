---- MODULE guard_disjunction_by_name_later ----
\* In an action, a disjunct after a true one is still evaluated, through a
\* name too: its error is reported.
EXTENDS Naturals
VARIABLE turn
Init == turn = 0
Open == turn >= 0 \/ 7 \div turn = 1
Step == Open /\ turn' = 0
====
INIT Init
NEXT Step
