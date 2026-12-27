---- MODULE infinite_to_json ----
\* A function over Nat is not taken as an empty one by the override (#1318).
EXTENDS Naturals, TLC, Json
ASSUME PrintT(ToJson([x \in Nat |-> x]))
====
