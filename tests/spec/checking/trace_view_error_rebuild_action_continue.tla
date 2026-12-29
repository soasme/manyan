\* options: -workers 1 -continue
---- MODULE trace_view_error_rebuild_action_continue ----
\* But an action after that of the successor is not reached: the VIEW's
\* error is the one of the behavior (#1693).
EXTENDS Integers
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 0 /\ x' = 1 + TRUE
Next == A \/ B
Inv == x < 1
Con == x <= 0
V == IF x = 1 THEN 1 \div 0 ELSE x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTRAINT Con
VIEW V
