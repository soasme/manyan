---- MODULE refusal_real_tlc ----
\* As TLC without -strict. With it: refusal_real.
EXTENDS Naturals
VARIABLE x
Init == x = 1.5
Next == UNCHANGED x
====
INIT Init
NEXT Next
