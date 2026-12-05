---- MODULE trace_spec_deadlock ----
\* The trace spec of a deadlock asserts, as of an invariant violation,
\* that its last state is not reached.
\* options: -generateSpecTE
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
