---- MODULE invariant_eval_constraint_module ----
\* (tlc-002) An invariant fails to evaluate on a successor outside the
\* CONSTRAINT: TLC replays it, meets the module's error again, and exits
\* with that error's status; no state is left on the queue.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bound == x < 1
Inv == x = 0 \/ Head(<<>>) = 1
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Bound
