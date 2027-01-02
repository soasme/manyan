---- MODULE variants_unsafe_error ----
\* VariantGetUnsafe under another tag has no value: a record has no such field.
EXTENDS Variants
VARIABLE x
Init == x = VariantGetUnsafe("Beer", Variant("Water", 1))
Next == UNCHANGED x
====
INIT Init
NEXT Next
