---- MODULE estimate_observed ----
EXTENDS Naturals
\* From 1E-10, TLC also gives one from the closest two fingerprints.
\* estimates
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == \/ a < 31 /\ a' = a + 1 /\ UNCHANGED <<b, c>>
        \/ b < 31 /\ b' = b + 1 /\ UNCHANGED <<a, c>>
        \/ c < 31 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
