---- MODULE dfid_liveness ----
\* -dfid checks no temporal property: TLC refuses one.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Live == <>(x = 2)
====
INIT Init
NEXT Next
PROPERTY Live
