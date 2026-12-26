---- MODULE instance_in_substitution ----
\* A recursive operator of an instance whose substitution calls it through
\* another instance: its level is found, without end of recursion (#1176).
EXTENDS Naturals
VARIABLE x
I1 == INSTANCE Inner WITH C <- x
I2 == INSTANCE Inner WITH C <- (I1!R(1) < 3)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Small == I2!R(1)
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
