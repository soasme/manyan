---- MODULE trace_rebuild_too_many_positions ----
\* An invariant fails to evaluate and the trace to it cannot be rebuilt, a step having too many successors: where the rebuild was is printed. (#963)
\* options: -maxSetSize 100
EXTENDS Naturals
VARIABLE x
F == [i \in {0} |-> 0]
Init == x = 0
Next == IF x = 0 THEN x' \in 1..201 ELSE UNCHANGED x
Ok == IF x = 1 THEN F[x] = 0 ELSE TRUE
====
INIT Init
NEXT Next
INVARIANT Ok
