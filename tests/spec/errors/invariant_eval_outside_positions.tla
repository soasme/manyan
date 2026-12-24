---- MODULE invariant_eval_outside_positions ----
\* An invariant failing to evaluate on a state outside the CONSTRAINT: TLC
\* replays the step and prints the invariant's nested positions (#227).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == 1 \div (x - 1) < 5
Con == x <= 0
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Con
