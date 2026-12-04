---- MODULE trace_init_unspecified ----
\* Trace in Init before a variable is set fails, naming the first unset.
EXTENDS Naturals, TLC, TLCExt
VARIABLES x, y
Init == x = 0 /\ PrintT(Trace) /\ y = 0
Next == UNCHANGED <<x, y>>
====
INIT Init
NEXT Next
