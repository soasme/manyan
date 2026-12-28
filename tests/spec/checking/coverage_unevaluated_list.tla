---- MODULE coverage_unevaluated_list ----
\* options: -coverage 1
\* A list or IF within a list, never evaluated, is printed part by part
EXTENDS Naturals
VARIABLES x, y
Init == /\ x = 0
        /\ y = 0
Next == /\ x = 5
        /\ x' = 1 /\ y' = y
        /\ IF x = 0 THEN x' = 1 /\ y' = 1 ELSE x' = 0 /\ y' = 0
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
