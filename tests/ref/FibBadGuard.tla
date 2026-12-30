---- MODULE FibBadGuard ----
\* A recursive function over Nat that applies itself at k - 2 below IF k = 0: strong recursion needs IF k < 2 (or more),
\* so TLA+ leaves its values to a function that satisfies the definition, which ref does not find.
EXTENDS Integers
VARIABLE n
f[k \in Nat] == IF k = 0 THEN k ELSE f[k - 2]
Init == n = 0
Next == n < 2 /\ n' = n + 1
Inv == f[n] = 0
====
