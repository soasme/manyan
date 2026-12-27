---- MODULE trace_spec_unmatched ----
\* options: -allow-io
\* examples/trace/TraceSpec.tla on a trace whose third event the lock cannot take: TraceMatched is violated. (#183)
EXTENDS TraceSpec

VARIABLES holder, count

vars == <<holder, count>>

Lock(n) == holder = "none" /\ holder' = n /\ count' = count + 1
Unlock(n) == holder = n /\ holder' = "none" /\ UNCHANGED count

Init == TraceInit /\ holder = "none" /\ count = 0

Next == \/ IsEvent("Lock")   /\ Lock(Event.nid)   /\ Logged("count", count')
        \/ IsEvent("Unlock") /\ Unlock(Event.nid) /\ Logged("count", count')

View == TraceView(vars)
====
INIT Init
NEXT Next
VIEW View
PROPERTY TraceMatched
CHECK_DEADLOCK FALSE
