---- MODULE variants_basic ----
\* Variants: a variant has its tag and its value; a set of them holds both shapes.
EXTENDS Naturals, Variants
VARIABLE x
Some(v) == Variant("Some", v)
None == Variant("None", UNIT)
Init == x \in {Some(1), Some(2), None, Variant("Str", "s"), Variant("Rec", [a |-> 1])}
Next == UNCHANGED x
Inv == /\ VariantTag(x) \in {"Some", "None", "Str", "Rec"}
       /\ VariantTag(x) = "Some" => VariantGetUnsafe("Some", x) \in 1..2
       /\ VariantGetOrElse("Some", x, 0) \in 0..2
       /\ VariantGetOrElse("Rec", x, [a |-> 9]).a \in {1, 9}
       /\ Some(1) # Some(2) /\ Some(1) # Variant("Other", 1) /\ Some(1) = Variant("Some", 1)
       /\ VariantGetOrElse("Some", None, 7) = 7
       /\ VariantGetOrElse("None", None, 7) = UNIT
====
INIT Init
NEXT Next
INVARIANT Inv
