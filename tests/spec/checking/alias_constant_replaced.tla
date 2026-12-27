---- MODULE alias_constant_replaced ----
\* A declared constant replaced by a definition is that definition as an
\* ALIAS. (#1186)
EXTENDS Naturals
CONSTANT Shown
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
Twice == [double |-> 2 * x]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
ALIAS Shown
CONSTANT Shown <- Twice
