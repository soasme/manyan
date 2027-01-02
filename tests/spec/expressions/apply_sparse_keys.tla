---- MODULE apply_sparse_keys ----
\* v[x] of a variable that is a function whose integer keys do not count up
\* by one, or whose keys are model values and an integer: each key gives
\* its value, and a number between the keys is not in the domain.
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES f, g, n
Init == /\ f = [k \in {1, 2, 5} |-> 10 * k]
        /\ g = [k \in {a, b, 3} |-> IF k = 3 THEN 0 ELSE 1]
        /\ n = 2
Next == n' = n + 1 /\ UNCHANGED <<f, g>>
Inv == /\ f[1] = 10 /\ f[2] = 20 /\ f[5] = 50
       /\ g[a] = 1 /\ g[b] = 1 /\ g[3] = 0
       /\ n < 3 \/ f[n] = 50
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANTS a = a b = b
