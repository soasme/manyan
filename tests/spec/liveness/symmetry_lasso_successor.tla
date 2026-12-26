---- MODULE symmetry_lasso_successor ----
\* Under SYMMETRY a state predicate is judged on the successor as generated,
\* not on the state kept for it: no violation here (#839).
EXTENDS TLC
CONSTANTS u, v
VARIABLE cur
Live == cur = u /\ [][cur' \in {u, v} \ {cur}]_cur /\ WF_cur(cur' \in {u, v} \ {cur})
Sees == <>(cur = v)
Swap == Permutations({u, v})
====
CONSTANTS u = u v = v
SPECIFICATION Live
PROPERTY Sees
SYMMETRY Swap
