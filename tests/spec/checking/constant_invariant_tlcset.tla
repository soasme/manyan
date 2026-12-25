---- MODULE constant_invariant_tlcset ----
\* semantics: TLCSet(1, 2) \/ TRUE has no variable, so it is constant-level, and Inv is warned of.
\* TLC: constant_invariant_tlcset_tlc.
\* options: -strict
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCSet(1, 2) \/ TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
