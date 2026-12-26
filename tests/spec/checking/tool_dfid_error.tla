---- MODULE tool_dfid_error ----
\* -dfid with -tool: each of the search's messages is framed.
\* options: -tool -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = IF x = 2 THEN x + TRUE ELSE x + 1
====
INIT Init
NEXT Next
