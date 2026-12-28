---- MODULE estimate_dfid ----
EXTENDS Naturals
\* With -dfid, TLC gives both estimates, however small.
\* estimates
\* options: -dfid 30 -workers 1
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == \/ a < 7 /\ a' = a + 1 /\ UNCHANGED <<b, c>>
        \/ b < 7 /\ b' = b + 1 /\ UNCHANGED <<a, c>>
        \/ c < 7 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
