---- MODULE invariant_eval_replay_dfid ----
\* (#1121) An invariant fails to evaluate under -dfid: TLC expands the state
\* again, meets the error of another disjunct, silent, and exits with its
\* status (255).
\* options: -deadlock -dfid 100 -workers 1
EXTENDS Integers, Sequences
VARIABLES x, step
Init == x = TRUE /\ step = 0
Next ==
  \/ x' = FALSE /\ step' = step + 1
  \/ x' \in {Head(<<>>)} /\ step' = step + 1
Inv == IF x THEN TRUE ELSE CHOOSE b \in {} : TRUE
Bound == step <= 4
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Bound
