---- MODULE print_subset_key ----
\* semantics: Inv is TRUE: printing is no part of a value's meaning.
\* TLC: print_subset_key_tlc.
\* options: -strict
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == PrintT([e \in {SUBSET Int} |-> x])
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
