---- MODULE init_packed_large ----
\* An Init of 2^20 candidates: -jit waits for its build before the first, and the
\* generated code counts them all, as the engine does.
\* lowered: none given up
EXTENDS Naturals
VARIABLES x, y, z
Gen == /\ x \in 0 .. 127
       /\ y \in 0 .. 127
       /\ z \in 0 .. 63
Init == Gen /\ (x + y + z) % 5 = 0 /\ x # z
Next == /\ x' = x
        /\ y' = y
        /\ z' = z
TypeOK == Gen
====

INIT Init
NEXT Next
INVARIANT TypeOK
