---- MODULE MutualFcnFar ----
\* As MutualFcn, but fact[n] applies fact1 two below: where the guard is x = 0, n - 2 may leave Nat.
EXTENDS Naturals
VARIABLE x
RECURSIVE fact
fact1[n \in Nat] == fact[n]
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact1[n - 2]
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == fact1[x] = fact[x]
====
