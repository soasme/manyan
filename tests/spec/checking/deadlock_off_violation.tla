---- MODULE deadlock_off_violation ----
\* -deadlock reports no deadlock: a state constraint or a later invariant
\* still ends the search, its trace by -difftrace.
\* options: -deadlock -difftrace -dumpTrace json trace.json -workers 1
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ UNCHANGED y
        \/ x = 2 /\ y = 0 /\ y' = 1 /\ UNCHANGED x
Inv == y = 0
====
INIT Init
NEXT Next
INVARIANT Inv
