---- MODULE unchanged_many ----
\* UNCHANGED of several variables, some given values before it, one named
\* twice: each kept or compared, as their conjunction.
EXTENDS Naturals
VARIABLES a, b, c, d
vars == <<a, b, c, d>>
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Step == a < 3 /\ a' = a + 1 /\ UNCHANGED <<b, c, b, d>>
Same == b' = b /\ c' \in {c, c + 1} /\ UNCHANGED <<a, b, c, d>>
Swap == c' = d /\ d' = c /\ UNCHANGED <<a, c, b>>
Next == Step \/ Same \/ Swap \/ (b < 2 /\ b' = b + 1 /\ UNCHANGED <<a, c, d>>)
Inv == c = 0 /\ d = 0
====

INIT Init
NEXT Next
INVARIANT Inv
