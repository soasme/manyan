---- MODULE constant_alias ----
\* A constant named as the alias: as TLC, it cannot be a constant.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Inv == x < 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT C = {}
ALIAS C
\* options: -deadlock
