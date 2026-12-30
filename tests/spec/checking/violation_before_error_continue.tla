\* options: -workers 1 -continue
---- MODULE violation_before_error_continue ----
\* With -continue TLC does a step that fails again: the successors of the
\* actions before the one that fails violate again, those outside the model
\* or breaking an action property (#1694).
EXTENDS Integers
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 2
B == x = 0 /\ x' = 1 \div 0
Next == A \/ B
Inv == x < 1
Con == x <= 0
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTRAINT Con
