---- MODULE constant_invariant_tlcset_tlc ----
\* TLC has no worker to set a register for as it computes its constants, so
\* Inv is none of them, and it is not warned of. (soasme/manyan#310)
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCSet(1, 2) \/ TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
