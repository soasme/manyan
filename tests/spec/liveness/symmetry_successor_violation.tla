---- MODULE symmetry_successor_violation ----
\* As symmetry_lasso_successor, where judging the successor finds a
\* violation (#839).
EXTENDS TLC
CONSTANTS u, v
VARIABLES who, at
Start == who \in {u, v} /\ at = 0
Go == at = 0 /\ who' \in {u, v} /\ at' = 1
Hop == at = 1 /\ who' \in {u, v} \ {who} /\ at' = 1
Live == Start /\ [][Go \/ Hop]_<<who, at>>
Home == (at = 1 /\ who = v) ~> (at = 0)
Swap == Permutations({u, v})
====
SPECIFICATION Live
CONSTANTS u = u v = v
PROPERTY Home
SYMMETRY Swap
