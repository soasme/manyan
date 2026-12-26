---- MODULE refusal_not_enumerable_tlc ----
\* As TLC without -strict. With it: refusal_not_enumerable.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inv == \A n \in Nat : n >= x
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT Inv
