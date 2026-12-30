---- MODULE string_low_byte_tlc ----
\* TLC's fingerprint takes the low byte of each UTF-16 unit of a string, so
\* "é" (U+00E9) and "ǩ" (U+01E9), not equal, make one state, and Inv passes.
\* (soasme/manyan#1416)
EXTENDS Naturals
VARIABLE s
Init == s \in {"é", "ǩ"}
Next == UNCHANGED s
Inv == s = "é"
====
INIT Init
NEXT Next
INVARIANT Inv
