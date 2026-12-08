---- MODULE invariant_eval_replay ----
\* (tlc-007) An invariant fails to evaluate on a successor inside the
\* CONSTRAINT: TLC's replay skips it as seen and meets the error of another
\* disjunct, whose status (255) it exits with.
\* options: -deadlock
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
