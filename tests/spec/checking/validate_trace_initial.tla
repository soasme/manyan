---- MODULE validate_trace_initial ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* The trace's first state is no initial state.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
====
INIT Init
NEXT Next
