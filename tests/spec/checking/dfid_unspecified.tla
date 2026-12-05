---- MODULE dfid_unspecified ----
\* -dfid: a successor not completely specified ends the search, its trace
\* to the successor.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == IF x < 2 THEN x' = x + 1 /\ y' = y ELSE x' = x + 1
====
INIT Init
NEXT Next
