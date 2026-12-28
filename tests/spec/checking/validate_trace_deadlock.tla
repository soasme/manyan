---- MODULE validate_trace_deadlock ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* The trace goes on where Next has no step: x is 2 and the trace has a third state.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
