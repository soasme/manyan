---- MODULE dfid_coverage_violated ----
\* -coverage under -dfid: the trace counts nothing again.
\* options: -dfid 10 -workers 1 -coverage 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
