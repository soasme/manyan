---- MODULE exists_shared_set ----
\* (tlc-020) Workers share the value an \E of Next binds, a set they
\* fingerprint at once; each state holds 1..8.
\* options: -workers 4 -deadlock
EXTENDS Naturals
VARIABLES n, x
Init == n \in 1..2000 /\ x = {}
Next == \E p \in {{8, 7, 6, 5, 4, 3, 2, 1}} : x = {} /\ x' = p /\ UNCHANGED n
Inv == x \in {{}, 1..8}
====
INIT Init
NEXT Next
INVARIANT Inv
