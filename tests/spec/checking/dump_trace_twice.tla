---- MODULE dump_trace_twice ----
\* (#1277) -dumpTrace with a format given again writes its last file alone.
\* options: -dumpTrace json a.json -dumpTrace JSON b.json
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
