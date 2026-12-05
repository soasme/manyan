---- MODULE continue ----
\* options: -tool -continue
\* With -continue each violation is reported, the search going on.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 1 /\ x # 2
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
