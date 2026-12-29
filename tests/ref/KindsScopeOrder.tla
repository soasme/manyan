---- MODULE KindsScopeOrder ----
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
D == LET F(S) == 1 IN F({1} \X {2})
A == LET F(a) == a IN n = 1
====
