---- MODULE variants_library ----
\* Variants and Option are in Apalache's library: EXTENDS finds them with
\* no file beside the specification.
\* options: -length 2
EXTENDS Integers, Variants, Option
VARIABLES
    \* @type: A(Int) | B(Str);
    v,
    \* @type: $option;
    o
\* @typeAlias: option = Some(Int) | None(UNIT);
Init == v = Variant("A", 1) /\ o = None
Next == /\ v' = IF VariantTag(v) = "A" THEN Variant("B", "b") ELSE Variant("A", 2)
        /\ o' = Some(1)
Inv == /\ VariantTag(v) \in {"A", "B"}
       /\ OptionGetOrElse(o, 1) = 1
====
INIT Init
NEXT Next
INVARIANT Inv
