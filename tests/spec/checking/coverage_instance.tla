---- MODULE coverage_instance ----
\* options: -coverage 1 -fp 0
\* Coverage through an instance: its substitutions and the definition it
\* names count under the call.
EXTENDS Naturals
VARIABLES u, v
I == INSTANCE CoverageInner WITH z <- u, K <- 2
Init == \/ u = 0 /\ v = TRUE
        \/ \E k \in {1, 2} : u = k /\ v = FALSE
Next == \/ I!Step /\ v' = ~v
        \/ IF u > 2 THEN u' = 0 /\ UNCHANGED v ELSE FALSE
TypeOK == u \in 0..4 /\ v \in BOOLEAN
====
INIT Init
NEXT Next
INVARIANT TypeOK
