---- MODULE jit_incinv_shared ----
\* Two invariants that call one definition read the variables it reads:
\* Inv2, with x, is run where x changes though Inv1 was walked first.
\* lowered: none given up
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0 .. 5 /\ y \in 0 .. 2
Init == x = 0 /\ y = 0
Up == x < 5 /\ x' = x + 1 /\ UNCHANGED y
Side == y < 2 /\ y' = y + 1 /\ x < 2 /\ UNCHANGED x
Next == Side \/ Up
Big == x < 3
Inv1 == Big \/ y < 3
Inv2 == Big
====

INIT Init
NEXT Next
INVARIANT TypeOK Inv1 Inv2
CHECK_DEADLOCK FALSE
