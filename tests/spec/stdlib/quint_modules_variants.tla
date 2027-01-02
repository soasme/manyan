---- MODULE quint_modules_variants ----
\* Variants is built in, as Quint's TLA+ extends it: each operator gives a
\* value, and a near miss does not. A variant is tagged; VariantFilter gives
\* the payloads of its tag, FALSE and 0 among them.
EXTENDS TLC, Variants
VARIABLE x
A(v) == Variant("A", v)
B(v) == Variant("B", v)
Check(name, ok) == Assert(ok, name)
Init == /\ x = UNIT
        /\ Check("UNIT", UNIT = "U_OF_UNIT" /\ UNIT # "U_OF_UNI")
        /\ Check("Variant", A(1) = Variant("A", 1) /\ A(1) # B(1) /\ A(1) # A(2))
        /\ Check("VariantTag", VariantTag(A(1)) = "A" /\ VariantTag(B(1)) # "A")
        /\ Check("VariantGetUnsafe", VariantGetUnsafe("A", A(FALSE)) = FALSE /\ VariantGetUnsafe("A", A(1)) # 2)
        /\ Check("VariantGetOrElse", VariantGetOrElse("A", A(1), 9) = 1 /\ VariantGetOrElse("B", A(1), 9) = 9 /\ VariantGetOrElse("A", A(0), 9) # 9)
        /\ Check("VariantFilter", VariantFilter("B", {A(1), B(0), B(2)}) = {0, 2} /\ VariantFilter("B", {A(1), B(2)}) # {1, 2} /\ VariantFilter("C", {A(1)}) = {})
Next == UNCHANGED x
Inv == x = UNIT
====
INIT Init
NEXT Next
INVARIANT Inv
