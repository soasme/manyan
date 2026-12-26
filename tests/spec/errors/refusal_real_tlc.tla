---- MODULE refusal_real_tlc ----
\* refusal_real's refusal, in TLC's words alone.
EXTENDS Integers
VARIABLE x
I == x < 1.5
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
