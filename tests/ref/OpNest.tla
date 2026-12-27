---- MODULE OpNest ----
\* An instance of OpNestN, whose own instance substitutes a definition
\* written before it: proved as written.
EXTENDS Naturals
VARIABLE v
J == INSTANCE OpNestN
Init == v = 0
Next == J!Next
Inv == v <= 7
====
