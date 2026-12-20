---- MODULE OpBare ----
\* An instance with a parameter of OpBareN, where an operator is passed
\* alone (I(c)!Twice as LAMBDA q : I!Twice(c, q)): proved as written.
EXTENDS Naturals
VARIABLE v
I(c) == INSTANCE OpBareN WITH C <- c
Init == v = 0
Next == I(1)!Next \/ I(2)!Next
Inv == v <= 40
====
