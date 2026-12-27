---- MODULE coverage_test_assigned ----
\* options: -coverage 1
\* A step that tests an assigned x' looks it up: neither the test nor x' counts, as TLC.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x' \in 0..3
        /\ x' \in {0, 1, 2}
        /\ x' = 1 + 0
        /\ y' = y
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
