---- MODULE LocalStd ----
\* FiniteSets as a file beside the module, which SANY reads in place of the
\* standard one: its operators are in scope (they were reported undefined).
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == Cardinality({x, x + 1}) = 2
====
