---- MODULE refusal_unbounded_tlc ----
\* As TLC without -strict. With it: refusal_unbounded.
EXTENDS Naturals
VARIABLE x
Init == x = 0 /\ \E y : y = x
Next == UNCHANGED x
====
INIT Init
NEXT Next
