---- MODULE init_packed_violation ----
\* An initial state of the packed count that violates an invariant: the engine
\* computes Init and reports it, with the states before it kept as before.
EXTENDS Naturals
VARIABLES x, f
Init == /\ x \in 0 .. 5
        /\ f \in [1 .. 2 -> 0 .. 3]
        /\ x # f[1]
Next == x' = x /\ f' = f
Inv == ~(x = 2 /\ f[1] = 1 /\ f[2] = 3)
====

INIT Init
NEXT Next
INVARIANT Inv
