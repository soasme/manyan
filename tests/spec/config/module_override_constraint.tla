---- MODULE module_override_constraint ----
\* C <- [M] CF leaves CONSTRAINT C what C says (#1194: Manyan cut the
\* states CF cuts), and C2 = [M] FALSE leaves INVARIANT C2 what C2 says.
EXTENDS Naturals
VARIABLE x
C == x < 5
C2 == x < 4
CF == x < 1
Init == x = 0
Next == x' = (x + 1) % 3
====
INIT Init
NEXT Next
CONSTRAINT C
INVARIANT C2
CONSTANT C <- [module_override_constraint] CF
CONSTANT C2 = [module_override_constraint] FALSE
