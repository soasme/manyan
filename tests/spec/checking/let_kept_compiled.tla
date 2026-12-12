---- MODULE let_kept_compiled ----
\* A LET definition in an invariant computed where first used, again for
\* each k: f[k] is not computed outside f's domain, and w is 3 * k for
\* each k, not the first k's.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
f == [i \in 0..x |-> 2 * i]
Inv == \A k \in 0..3 : LET v == f[k]
                           w == v + k IN
                       k \in DOMAIN f => (w = 3 * k /\ w + w = 6 * k)
====
INIT Init
NEXT Next
INVARIANT Inv
