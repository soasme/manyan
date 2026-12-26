---- MODULE subset_product_overflow ----
\* SUBSET of a product past 2^31 elements: TLC counts the product and stops,
\* before any of it is built (#838).
EXTENDS Integers
VARIABLE x
Init == x \in SUBSET ({"a", "b", "c"} \X (5..900000004))
Next == x' = x
====
INIT Init
NEXT Next
