---- MODULE dfid_coverage ----
\* -coverage under -dfid: TLC counts no new states there.
\* options: -dfid 10 -workers 1 -coverage 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
C == x < 2
====
INIT Init
NEXT Next
CONSTRAINT C
CHECK_DEADLOCK FALSE
