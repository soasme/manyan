---- MODULE module_override_unscoped ----
\* An unscoped line before a [M] line for the same name: the unscoped line wins.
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
