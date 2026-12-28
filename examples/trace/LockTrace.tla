----------------------------- MODULE LockTrace -----------------------------
(* A lock and a trace of it: two nodes, one holder at a time. *)
EXTENDS TraceSpec

VARIABLES holder, count

vars == <<holder, count>>

Lock(n) == holder = "none" /\ holder' = n /\ count' = count + 1
Unlock(n) == holder = n /\ holder' = "none" /\ UNCHANGED count

Init == TraceInit /\ holder = "none" /\ count = 0

Next == \/ IsEvent("Lock")   /\ Lock(Event.nid)   /\ Logged("count", count')
        \/ IsEvent("Unlock") /\ Unlock(Event.nid) /\ Logged("count", count')

View == TraceView(vars)
=============================================================================
