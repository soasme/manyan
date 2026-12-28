\* -continue, an invariant that fails to evaluate on two successors of one
\* state: TLC reaches the second as it replays the step, and its trace names
\* the action that gave it, not the first one's.
\* options: -continue
---- MODULE continue_replay_action_label ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Left == a < 2 /\ a' = a + 1 /\ b' = b
Right == b < 2 /\ b' = b + 1 /\ a' = a
Next == Left \/ Right
Inv == 1 \div (2 - a - b) >= 0
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
