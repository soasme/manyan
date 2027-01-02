---- MODULE monolith_variants ----
\* A module of the spec's own file named Variants is the spec's, not the built-in one.
EXTENDS Naturals, Variants
VARIABLE x
Init == x = Variant(1, 2)
Next == UNCHANGED x
Inv == x = 3 /\ UNIT = 5
====
---- MODULE Variants ----
EXTENDS Naturals
UNIT == 5
Variant(a, b) == a + b
====
INIT Init
NEXT Next
INVARIANT Inv
