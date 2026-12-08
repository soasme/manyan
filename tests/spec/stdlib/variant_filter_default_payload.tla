---- MODULE variant_filter_default_payload ----
\* (apalache-bmc-022) VariantFilter keeps the payloads of its tag, FALSE
\* and 0 among them, beside variants of another tag. Variants is
\* Apalache's module, in variant_filter_default_payload.files.
EXTENDS Variants, TLC
VARIABLE x
Init == /\ x = FALSE
        /\ VariantFilter("B", {Variant("A", TRUE), Variant("B", FALSE)}) = {FALSE}
        /\ VariantFilter("B", {Variant("A", 1), Variant("B", 0)}) = {0}
Next == UNCHANGED x
Inv == x
====
INIT Init
NEXT Next
INVARIANT Inv
