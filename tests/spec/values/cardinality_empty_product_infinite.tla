---- MODULE cardinality_empty_product_infinite ----
\* An empty factor makes a product or function set empty, Nat beside it or not.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(<<Cardinality((1..0) \X Nat), Cardinality([x : Nat, y : {}]), Cardinality([Nat -> 1..0])>>)
VARIABLE idle
Start == idle = TRUE
Step == UNCHANGED idle
====
INIT Start
NEXT Step
