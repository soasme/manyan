---- MODULE load_trace ----
\* -loadTrace json FILE replays the behavior -dumpTrace json wrote: the
\* states found must be its states, level by level. Dumped again, it is
\* the file read.
\* options: -loadTrace json trace.json -dumpTrace json trace.json
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
Next == \/ x < 4 /\ x' = x + 1 /\ y' \in {y, 1 - y}
        \/ x = 4 /\ UNCHANGED <<x, y>>
Inv == x + y < 4
====
INIT Init
NEXT Next
INVARIANT Inv
