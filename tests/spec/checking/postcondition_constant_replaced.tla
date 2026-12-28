---- MODULE postcondition_constant_replaced ----
\* A declared constant replaced by a definition is that definition as a
\* POSTCONDITION. (#1186)
EXTENDS Naturals
CONSTANT Post
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
P2 == 1 = 2
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
POSTCONDITION Post
CONSTANT Post <- P2
