---- MODULE validate_trace_name ----
\* options: -validateTrace trace.ndjson
\* A trace's state names only variables, or fields from #.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
====
INIT Init
NEXT Next
