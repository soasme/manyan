---- MODULE dfid_dump ----
\* options: -dfid 9 -workers 1 -dump states
\* -dfid takes -dump, as TLC, and checks the model (#1369).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
