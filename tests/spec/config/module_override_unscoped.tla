---- MODULE module_override_unscoped ----
\* An unscoped line wins over a [M] line for the same name, in either order:
\* T is F where the specification says it and where the configuration does.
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
INVARIANT Uses
CONSTANT T <- F
CONSTANT T <- [module_override_unscoped] C
