---- MODULE infinite_is_a_bag ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, Bags
ASSUME PrintT(IsABag([x \in Nat |-> x]))
====
