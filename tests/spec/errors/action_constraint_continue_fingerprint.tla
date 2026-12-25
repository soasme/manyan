---- MODULE action_constraint_continue_fingerprint ----
\* Going on past an ACTION_CONSTRAINT error TLC cannot fingerprint: its block once,
\* then the behavior again.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Con == (IF {1} \subseteq 1 THEN TRUE ELSE FALSE) \/ x' >= x
====
INIT Init
NEXT Next
ACTION_CONSTRAINT Con
\* options: -continue
