---- MODULE init_packed ----
\* An Init of x \in S for each variable, then a filter: -jit counts it through
\* packed words, in the engine's order; TypeOK is made of Init's conjuncts.
\* lowered: none given up
EXTENDS Naturals, FiniteSets
VARIABLES x, f, s
Gen == /\ x \in 0 .. 3
       /\ f \in [1 .. 2 -> 0 .. 2]
       /\ s \in SUBSET {1, 2, 3}
Init == Gen /\ f[1] <= f[2] /\ Cardinality(s) # x
Next == /\ x' = (x + 1) % 4
        /\ f' = f
        /\ s' = s
TypeOK == Gen
Small == x < 4
====

INIT Init
NEXT Next
INVARIANT TypeOK Small
