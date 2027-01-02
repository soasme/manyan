---- MODULE ShadowInvB ----
\* A bound variable that redeclares a LET name, which SANY refuses: in an invariant.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
I == LET x == 2 IN \E x : x = 2
====
