---- MODULE continue_checkpoint ----
\* (#1265) -checkpoint with -continue, which TLC accepts.
\* options: -continue -checkpoint 30 -deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
