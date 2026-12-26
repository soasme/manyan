---- MODULE instance_level_named ----
\* TLCGet named through a named INSTANCE reads the state too (#1080).
EXTENDS Naturals
VARIABLE x
I == INSTANCE instance_level_named_base
Init == x = 0
Next == x < 5 /\ x' = x + 1
C == I!TLCGet("level") < 3
====
INIT Init
NEXT Next
INVARIANT C
CHECK_DEADLOCK FALSE
