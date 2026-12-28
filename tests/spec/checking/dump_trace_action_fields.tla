\* options: -dumpTrace tla trace.tla -deadlock
\* -dumpTrace tla writes an action's record as TLC builds it: name,
\* location, context, parameters.
---- MODULE dump_trace_action_fields ----
EXTENDS Naturals
VARIABLE n
Add(k) == n < 3 /\ n' = n + k
Init == n = 0
Next == \E k \in {2} : Add(k)
Small == n < 2
====
INIT Init
NEXT Next
INVARIANT Small
