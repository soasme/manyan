---- MODULE MutualFcnBad ----
\* As MutualFcn, but fact1[n] is applied where n is not smaller: fact[n] is n * fact1[n], which no expansion computes.
EXTENDS Naturals
VARIABLE x
RECURSIVE fact
fact1[n \in Nat] == fact[n]
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact1[n]
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == fact1[x] = fact[x] /\ fact[3] = 6
====
