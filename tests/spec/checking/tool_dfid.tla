---- MODULE tool_dfid ----
\* -dfid with -tool: each of the search's messages is framed.
\* options: -tool -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
