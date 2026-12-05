---- MODULE dfid_action_property ----
\* -dfid checks an action property on each step, the state it reaches new
\* or not.
\* options: -dfid 10 -deadlock -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
P == [][x < 2]_x
====
INIT Init
NEXT Next
PROPERTY P
