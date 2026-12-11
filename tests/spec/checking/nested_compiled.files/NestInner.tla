---- MODULE NestInner ----
EXTENDS Naturals
CONSTANT C
VARIABLE w
Range == 0..C
Step == w < C /\ w' = w + 1
Ok == w \in Range
====
