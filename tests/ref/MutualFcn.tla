---- MODULE MutualFcn ----
\* Recursive functions that apply each other (RECURSIVE), where each application
\* is of one below it: fact1[n] is fact[n], fact[n] is n * fact1[n - 1].
EXTENDS Naturals
VARIABLE x
RECURSIVE fact
fact1[n \in Nat] == fact[n]
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact1[n - 1]
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == fact1[x] = fact[x] /\ fact[3] = 6
====
