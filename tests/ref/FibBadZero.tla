---- MODULE FibBadZero ----
\* A recursive function over Nat that applies itself at k - 0 below IF k < 2: not strong recursion on k - j, 1 <= j <= 2,
\* so TLA+ leaves its values to a function that satisfies the definition, which ref does not find.
EXTENDS Integers
VARIABLE n
f[k \in Nat] == IF k < 2 THEN k ELSE f[k - 0]
Init == n = 0
Next == n < 2 /\ n' = n + 1
Inv == f[n] = n
====
