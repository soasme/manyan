---- MODULE NestMid ----
EXTENDS Naturals
CONSTANT Lim
VARIABLES v, u
I == INSTANCE NestInner WITH w <- v, C <- Lim + 1
Next == \/ I!Step /\ UNCHANGED u
        \/ u < v /\ u' = u + 1 /\ UNCHANGED v
Ok == I!Ok /\ u \in I!Range
====
