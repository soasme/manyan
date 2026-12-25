---- MODULE invariant_replaced_by_constant ----
\* A temporal definition replaced by a Boolean constant has the constant's level.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Pr == []<>(x = 1)
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT C = TRUE
CONSTANT Pr <- C
INVARIANT Pr
\* options: -deadlock
