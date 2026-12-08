---- MODULE trace_rebuild_choose ----
\* (tlc-024) Rebuilding the trace to a violated invariant, TLC generates
\* every successor of the action, and a CHOOSE without a witness in another
\* branch cuts the trace short: a RuntimeException, exit 12.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == TRUE /\ (x' = 1 \/ x' = CHOOSE y \in {} : TRUE)
Inv == x = 0
====
INIT Init
NEXT Next
INVARIANT Inv
