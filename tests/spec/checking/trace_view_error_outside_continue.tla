\* options: -workers 1 -continue
---- MODULE trace_view_error_outside_continue ----
\* A successor outside the CONSTRAINT, whose behavior fails to print: TLC does
\* the step again, finds each such violation again, and stops at the one that
\* fails to print, with no call stack (#1692).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 2 \/ x' = 1)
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
