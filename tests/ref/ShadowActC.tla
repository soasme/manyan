---- MODULE ShadowActC ----
\* A bound variable that redeclares a LET name, which SANY refuses: in an action.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1 /\ (LET x == 1 IN (CHOOSE x : x = 2) = 2)
====
