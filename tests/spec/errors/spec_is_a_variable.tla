---- MODULE spec_is_a_variable ----
EXTENDS Naturals
VARIABLES count, flag
Init == count = 0 /\ flag = "idle"
Next == count < 2 /\ count' = count + 1 /\ UNCHANGED flag
Behaviour == flag
====
SPECIFICATION Behaviour
CHECK_DEADLOCK FALSE
