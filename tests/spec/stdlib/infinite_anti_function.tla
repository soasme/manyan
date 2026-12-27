---- MODULE infinite_anti_function ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, Functions
ASSUME PrintT(AntiFunction([x \in Nat |-> x]))
====
