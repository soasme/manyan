---- MODULE infinite_is_injective ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, Functions
ASSUME PrintT(IsInjective([x \in Nat |-> x]))
====
