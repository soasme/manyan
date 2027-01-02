---- MODULE file_variants ----
\* Variants.tla on the spec's directory is read before the built-in Variants.
EXTENDS Naturals, Variants
VARIABLE x
Init == x = Variant(1, 2)
Next == UNCHANGED x
Inv == x = 3 /\ UNIT = 5
====
INIT Init
NEXT Next
INVARIANT Inv
