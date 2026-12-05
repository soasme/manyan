---- MODULE trace_spec ----
\* A simulation writes the trace spec of the behavior it reports too, and
\* names it after its counts.
\* options: -generateSpecTE -simulate num=3 -depth 5 -seed 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
