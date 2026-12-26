---- MODULE constant_postcondition ----
\* A constant named as the postcondition: as TLC, it cannot be a constant.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Inv == x < 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT C = {}
POSTCONDITION C
\* options: -deadlock
