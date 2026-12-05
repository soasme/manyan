---- MODULE deadlock ----
\* options: -tool
\* A deadlock, and the behavior to it.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
====
INIT Init
NEXT Next
