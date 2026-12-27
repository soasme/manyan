---- MODULE estimate_calculated ----
EXTENDS Naturals
\* Below 1E-10, TLC gives only the estimate from the number of states.
\* estimates
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == \/ a < 29 /\ a' = a + 1 /\ UNCHANGED <<b, c>>
        \/ b < 29 /\ b' = b + 1 /\ UNCHANGED <<a, c>>
        \/ c < 29 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
