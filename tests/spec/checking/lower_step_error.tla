---- MODULE lower_step_error ----
\* -comp lowers Step, the Assert in it computed by the engine over its
\* arguments: an error there, on a successor, is the engine's report.
EXTENDS Naturals, TLC
VARIABLES x, s
Init == x = 0 /\ s = {}
Next == \/ x < 3 /\ x' = x + 1 /\ s' = s
        \/ \E i \in 1 .. 3 : i \notin s /\ s' = s \cup {i} /\ x' = x
Step == [][Assert(x' # 2, "boom")]_<<x, s>>
TypeOK == x \in 0 .. 5 /\ s \in SUBSET (1 .. 3)
====

INIT Init
NEXT Next
INVARIANT TypeOK
PROPERTY Step
CHECK_DEADLOCK FALSE
