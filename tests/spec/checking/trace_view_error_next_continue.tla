\* options: -workers 1 -continue
---- MODULE trace_view_error_next_continue ----
\* The step doing Next again fails in: its error is the run's, exit 255 (#1692).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 1 \/ x' = 1 \div 0)
Inv == x < 1
Act == [][x' < 1]_x
Con == x <= 0
V == IF x = 1 THEN 1 \div 0 ELSE x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
PROPERTY Act
CONSTRAINT Con
VIEW V
