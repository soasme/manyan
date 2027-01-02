---- MODULE variants_filter ----
\* VariantFilter keeps the elements of a tag and drops the tag.
EXTENDS Naturals, Variants
VARIABLE s
Water(sparkling) == Variant("Water", [sparkling |-> sparkling])
Beer(strength) == Variant("Beer", [strength |-> strength])
Drinks == {Water(TRUE), Water(FALSE), Beer(2), Beer(5)}
Init == s \in SUBSET Drinks
Next == UNCHANGED s
Inv == /\ VariantFilter("Beer", s) \subseteq {[strength |-> 2], [strength |-> 5]}
       /\ VariantFilter("Water", Drinks) = {[sparkling |-> TRUE], [sparkling |-> FALSE]}
       /\ VariantFilter("Wine", s) = {}
       /\ VariantFilter("Beer", {}) = {}
       /\ (Beer(2) \in s) = ([strength |-> 2] \in VariantFilter("Beer", s))
       /\ \A d \in VariantFilter("Beer", Drinks) : d.strength > 1
====
INIT Init
NEXT Next
INVARIANT Inv
