---- MODULE symmetry_of_declared_constant ----
\* SYMMETRY names an operator: a declared constant is none, whatever its
\* value, {} too. (soasme/manyan#618)
EXTENDS Naturals
CONSTANT C
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT C = {}
SYMMETRY C
CHECK_DEADLOCK FALSE
