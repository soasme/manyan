---- MODULE exists_guard_hoisted ----
\* Conjuncts of an \E's body that read none of its names: tested once
\* where the set has elements, never where it is empty; one that fails,
\* reported.
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
Set(k, v) == f[k] = 0 /\ f' = [f EXCEPT ![k] = v] /\ x' = x
Inc == x < 2 /\ x' = x + 1 /\ f' = f
Never == \E v \in {} : f[9] = 0 /\ x' = v /\ f' = f
Empty == \E n \in 1..0 : f[9] = 0 /\ x' = n /\ f' = f
Err == x = 2 /\ \E v \in {1, 2} : f[x + 5] = 0 /\ x' = v /\ f' = f
Next == (\E k \in 1..2 : \E v \in {1, 2} : Set(k, v)) \/ Inc \/ Never \/ Empty \/ Err
====
INIT Init
NEXT Next
