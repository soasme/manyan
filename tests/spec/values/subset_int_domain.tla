---- MODULE subset_int_domain ----
\* TLC compares two SUBSET S by their sets, so SUBSET Int is found in a
\* function's domain without being enumerated. (soasme/manyan#512)
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == /\ SUBSET Int \in DOMAIN [e \in {SUBSET Int} |-> TRUE]
       /\ ((SUBSET Nat) :> x)[SUBSET Nat] = x
       /\ SUBSET SUBSET Int \in DOMAIN ((SUBSET SUBSET Int) :> x)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
