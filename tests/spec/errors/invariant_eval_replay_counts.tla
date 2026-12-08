---- MODULE invariant_eval_replay_counts ----
\* (tlc-007) As invariant_eval_replay with no other error: TLC's replay
\* adds the states it generates again to its counts.
\* options: -deadlock
EXTENDS Integers
VARIABLES x, step
Init == x = TRUE /\ step = 0
Next ==
  \/ x' = FALSE /\ step' = step + 1
  \/ x' \in {TRUE} /\ step' = step + 1
Inv == IF x THEN TRUE ELSE CHOOSE b \in {} : TRUE
Bound == step <= 4
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Bound
