---- MODULE action_named_true ----
\* A bare TRUE disjunct is an action named TRUE, and a constant definition one named after it, as TLC.
EXTENDS Naturals
VARIABLE n
Begin == n = 0
Keep == n' = n
T == 1 = 1
Advance == Keep \/ TRUE \/ T
====
INIT Begin
NEXT Advance
CHECK_DEADLOCK FALSE
