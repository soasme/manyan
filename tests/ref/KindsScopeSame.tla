---- MODULE KindsScopeSame ----
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
A == (LET F(a) == a IN n = 1) /\ (LET F(S) == 1 IN F({1} \X {2}) = 1)
====
