---- MODULE replaced_level_builtin ----
\* A constant operator replaced by TLCGet reads the state (#1084).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 8 /\ x' = x + 1
G(s) == 1
C == G("level") < 3
====
INIT Init
NEXT Next
CONSTRAINT C
CHECK_DEADLOCK FALSE
CONSTANT G <- TLCGet
