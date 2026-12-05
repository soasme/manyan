---- MODULE terse_dfid ----
\* -terse -dfid: the trace of the depth-first search prints its states as
\* they were made.
\* options: -terse -dfid 5 -workers 1
EXTENDS Naturals
VARIABLES g, h
Init == g = SUBSET {1, 2} /\ h = 0
Next == h' = h + 1 /\ g' = IF h = 0 THEN g ELSE [{1} -> {h}]
Inv == h < 2
====
INIT Init
NEXT Next
INVARIANT Inv
