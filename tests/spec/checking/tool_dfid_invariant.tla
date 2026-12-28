---- MODULE tool_dfid_invariant ----
\* -dfid with -tool: each of the search's messages is framed.
\* options: -tool -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
