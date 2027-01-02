---- MODULE variants_simulate ----
\* Variants and Apalache in a simulation: a counter whose steps are variants.
\* options: -simulate -depth 6 -seed 3
EXTENDS Naturals, Apalache, Variants
VARIABLE m
Init == m := Variant("Count", 0)
Next == m' := Variant("Count", VariantGetUnsafe("Count", m) + 1)
Bound == VariantGetOrElse("Count", m, 0) < 5
====
INIT Init
NEXT Next
INVARIANT Bound
