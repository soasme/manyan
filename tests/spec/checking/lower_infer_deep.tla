---- MODULE lower_infer_deep ----
\* More initial states than -comp's inference samples (4096), and a value
\* outside the sets it infers first reached five steps deep: the states
\* before it pack and run lowered code; x = 5 leaves x's set, so that
\* state is the engine's, and its trace and counts are as the default's.
EXTENDS Integers
VARIABLES x, y
Init == x \in 0 .. 4 /\ y \in 0 .. 5000 /\ (x = 0 \/ y < 4)
Step == x < 4 /\ x' = x + 1 /\ y' = y
Leave == x = 4 /\ y = 5000 /\ x' = 5 /\ y' = y
Next == Step \/ Leave
Below == x < 5
====
INIT Init
NEXT Next
INVARIANT Below
CHECK_DEADLOCK FALSE
