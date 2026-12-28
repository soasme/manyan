---- MODULE substituted_level_value ----
\* A value given by INSTANCE WITH keeps its level (#1085).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 8 /\ x' = x + 1
L == INSTANCE substituted_level_value_w WITH v <- TLCGet("level")
C == L!WOp
====
INIT Init
NEXT Next
CONSTRAINT C
CHECK_DEADLOCK FALSE
