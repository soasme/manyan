---- MODULE dfid_print ----
\* -dfid expands a state in each iteration that reaches it: its prints
\* show each time, at its depth.
\* options: -dfid 10 -deadlock -workers 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ PrintT(<<"from", x, TLCGet("level")>>) /\ x' = x + 1
====
INIT Init
NEXT Next
