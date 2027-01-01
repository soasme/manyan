---- MODULE init_packed_large_violation ----
\* An Init of 2^20 candidates with a late initial state that violates an invariant:
\* the generated code stops at it, the engine computes Init and reports it.
\* lowered: none given up
EXTENDS Naturals
VARIABLES x, y, z
Gen == /\ x \in 0 .. 127
       /\ y \in 0 .. 127
       /\ z \in 0 .. 63
Init == Gen /\ (x + y + z) % 5 = 0
Next == /\ x' = x
        /\ y' = y
        /\ z' = z
Inv == ~(x = 127 /\ y = 127 /\ z = 61)
====

INIT Init
NEXT Next
INVARIANT Inv
