---- MODULE module_override_scoped_first ----
\* A [M] line before the unscoped one for the same name: the unscoped line wins, as it does after.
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
