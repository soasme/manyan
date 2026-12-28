---- MODULE CfgNamesArg ----
\* A row names a model value in its argument and in its value, though the
\* module defines the name: `G(a)` is the row for the model value `a`, not
\* for the number the module defines `a` as.
EXTENDS Naturals
CONSTANT F(_), G(_)
VARIABLE x
a == 1
Init == x = 0
Next == x' = 1 - x
Inv == G(F(1)) = 2 /\ F(1) # a
====
