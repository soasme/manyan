---- MODULE dfid_continue ----
\* -dfid -continue reports a violated invariant or action property and goes
\* on: no error stops the search, which ends as one without; a deadlock does.
\* options: -dfid 10 -continue -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x # 2
P == [][x < 2]_x
====
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY P
