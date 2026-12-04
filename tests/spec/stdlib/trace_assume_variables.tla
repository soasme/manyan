---- MODULE trace_assume_variables ----
\* In an assumption of a spec with variables, Trace fails: its one state
\* has the variables undefined.
EXTENDS TLC, TLCExt
VARIABLE x
ASSUME PrintT(Trace)
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
