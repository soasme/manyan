---- MODULE trace_init_rebuilt ----
\* Init is evaluated again to rebuild the deadlocked behavior, and Trace
\* there is the initial state being built, as in the search.
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0 /\ PrintT(Trace)
Next == x < 1 /\ x' = x + 1
====
INIT Init
NEXT Next
