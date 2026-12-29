---- MODULE module_override_scoped_first ----
\* A [M] line before the unscoped one for the same name: the unscoped line wins, as it does after.
\* T is F where the specification says it: Uses fails at x = 1. Were C to win, Uses would hold.
EXTENDS Naturals
VARIABLE x
T == TRUE
F == x < 1
C == x < 5
Uses == T
Init == x = 0
Next == x' = (x + 1) % 3
====
