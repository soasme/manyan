---- MODULE validate_trace_last ----
\* options: -validateTrace trace.ndjson
\* The trace ends at x = 1, from where Next is an error: no step of the
\* trace leaves its last state, and the search takes none there.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = CHOOSE n \in 0..1 : n = x + 1
====
INIT Init
NEXT Next
