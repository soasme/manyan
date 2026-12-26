---- MODULE refusal_infinite_choose_tlc ----
\* refusal_infinite_choose's refusal, in TLC's words alone.
EXTENDS Integers
VARIABLE x
I == (CHOOSE n \in Nat : n > x) = 1
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
