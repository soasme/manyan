---- MODULE guard_disjunction_by_name ----
\* A state predicate that is a disjunction, named in an action's guard:
\* the action is split there, so each true disjunct makes its successor
\* and the states generated count them all.
EXTENDS Naturals
VARIABLE turn
Init == turn = 0
Open == turn = 0 \/ turn < 5 \/ FALSE
Step == Open /\ turn' = 1 - turn
====
INIT Init
NEXT Step
