---- MODULE constant_invariant_print_once ----
\* A constant invariant that fails: tried once before the search, as TLC.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == PrintT("inv") /\ (1 < "a")
====
INIT Init
NEXT Next
INVARIANT Inv
\* options: -deadlock
