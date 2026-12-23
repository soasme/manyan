---- MODULE validate_trace_stutter ----
\* options: -validateTrace trace.ndjson -validateReport report.json
\* A state repeated is a step of the trace only where Next allows it, as
\* each event is an action in TLC's trace validation; TLA+ has every
\* behavior stutter, but the trace's steps are Next's.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
====
INIT Init
NEXT Next
