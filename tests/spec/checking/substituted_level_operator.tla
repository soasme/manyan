---- MODULE substituted_level_operator ----
\* A built-in given by INSTANCE WITH reads the state (#1085).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 8 /\ x' = x + 1
L == INSTANCE substituted_level_operator_w WITH Get <- TLCGet
C == L!WOp
====
INIT Init
NEXT Next
INVARIANT C
CHECK_DEADLOCK FALSE
