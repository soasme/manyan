---- MODULE symmetry_no_next ----
\* A configuration with invariants and no NEXT says so before it evaluates
\* its SYMMETRY (#1033).
VARIABLE x
Perms == CHOOSE k \in {1} : FALSE
Init == x = 0
Inv == x = 0
====
INIT Init
INVARIANT Inv
SYMMETRY Perms
