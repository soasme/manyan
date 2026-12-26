---- MODULE refusal_infinite_quantifier_tlc ----
\* refusal_infinite_quantifier's refusal, in TLC's words alone.
EXTENDS Integers
VARIABLE x
I == \A n \in Nat : n >= x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
