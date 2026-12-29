---- MODULE string_low_byte ----
\* semantics: "é" and "ǩ" are two strings, so two initial states, and Inv is false in one.
\* TLC: string_low_byte_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE s
Init == s \in {"é", "ǩ"}
Next == UNCHANGED s
Inv == s = "é"
====
INIT Init
NEXT Next
INVARIANT Inv
