---- MODULE replaced_level_definition ----
\* K <- D is of the level of D (#1084).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 8 /\ x' = x + 1
K == TRUE
D == TLCGet("level") < 3
C == K
====
INIT Init
NEXT Next
INVARIANT C
CHECK_DEADLOCK FALSE
CONSTANT K <- D
