---- MODULE tlcset_negative_register ----
\* TLCSet of a negative register is TLC's error.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCSet(x - 1, 1)
====
INIT Init
NEXT Next
INVARIANT Inv
