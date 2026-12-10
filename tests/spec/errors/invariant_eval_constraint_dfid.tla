---- MODULE invariant_eval_constraint_dfid ----
\* options: -continue -dfid 3 -workers 1
\* As invariant_eval_constraint, by -dfid with -continue: TLC's replay of the
\* step after the search checks the successor outside the CONSTRAINT again,
\* and the error, which it does not print, sets the exit status (255).
\* (tlc-007) An invariant fails to evaluate on a successor outside the
\* CONSTRAINT: TLC's replay meets the same error, reports it as nested
\* (exit 75), and no state is left on the queue.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bound == x < 1
Inv == IF x = 0 THEN TRUE ELSE CHOOSE b \in {} : TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Bound
