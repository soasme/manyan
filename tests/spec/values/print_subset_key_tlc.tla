---- MODULE print_subset_key_tlc ----
\* TLC sizes a SUBSET to print it, as a function's key too, and fails on
\* Int. (soasme/manyan#519)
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
