---- MODULE ExtOwnInstMore ----
\* The same, extending one more module after it.
EXTENDS ExtOwnInstXA, ExtOwnInstRest
Inv == v \in 0..Top /\ (J!Zero \/ v > 0)
====
