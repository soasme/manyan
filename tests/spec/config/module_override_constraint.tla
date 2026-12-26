---- MODULE module_override_constraint ----
\* C <- [M] CF leaves CONSTRAINT C what C says (#1194: Manyan cut the
\* states CF cuts), and T = [M] FALSE leaves INVARIANT T true.
EXTENDS Naturals
VARIABLE x
T == TRUE
F == FALSE
C == x < 5
CF == x < 1
Uses == T
Init == x = 0
Next == x' = (x + 1) % 3
====
INIT Init
NEXT Next
CONSTRAINT C
INVARIANT T
CONSTANT C <- [module_override_constraint] CF
CONSTANT T = [module_override_constraint] FALSE
