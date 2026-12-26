---- MODULE module_override_invariant ----
\* CF <- [M] C leaves INVARIANT CF what CF says (#1194: Manyan checked C
\* and passed).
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
INVARIANT CF
CONSTANT CF <- [module_override_invariant] C
