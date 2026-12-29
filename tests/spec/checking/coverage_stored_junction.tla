---- MODULE coverage_stored_junction ----
\* options: -coverage 1
\* A list TLC splits because one conjunct's set has a cost
EXTENDS Naturals, TLC
VARIABLES x, y
Init == /\ Print("p", TRUE)
        /\ x = {1, 2}
        /\ y = [{1} -> {1, 2}]
Next == UNCHANGED <<x, y>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
