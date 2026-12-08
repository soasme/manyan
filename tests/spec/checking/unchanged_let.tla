---- MODULE unchanged_let ----
\* UNCHANGED e and e' = v find the variables of e through a LET, as TLC
\* does, in Next and under ENABLED (everystate-001).
\* options: -deadlock
VARIABLES x, z
Init == x = 0 /\ z = 0
Next == UNCHANGED (LET y == x IN y) /\ (LET w == 1 IN z)' = z
Inv == ENABLED UNCHANGED <<LET y == x IN y>> /\ ENABLED ((LET y == z IN y)' = z)
====
INIT Init
NEXT Next
INVARIANT Inv
