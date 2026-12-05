---- MODULE dfid_difftrace ----
\* -dfid -difftrace: an invariant's trace shows what each step changes.
\* options: -dfid 10 -deadlock -difftrace -workers 1
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = y
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
