---- MODULE validate_trace_missing ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* The trace skips a state: x goes from 1 to 3, where Next adds one.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Inc == x < 5 /\ x' = x + 1 /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Next == Inc \/ Flip
====
INIT Init
NEXT Next
