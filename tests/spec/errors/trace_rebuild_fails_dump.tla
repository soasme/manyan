---- MODULE trace_rebuild_fails_dump ----
\* options: -continue -dump dot states
\* An invariant fails to evaluate; TLC's replay of the step fails on the
\* Assert before it finds the successor again, and writes no edge for it.
\* (make fuzz-check seed 1215, trace_rebuild_fails with -continue -dump.)
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x + 1 /\ Assert(TLCGet("distinct") < 4, <<"rebuilt", x>>)
Inv == x < 3 \/ 1 \in x
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
