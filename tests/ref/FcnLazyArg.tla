---- MODULE FcnLazyArg ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, passed to an
\* operator: applied there, under DOMAIN, EXCEPTed, and handed on to another operator.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
At(f, k) == f[k]
Dom(f) == DOMAIN f
Upd(f, k, v) == [f EXCEPT ![k] = v]
Twice(f, k) == At(f, At(f, k))
ASSUME At(Id, 3) = 3 /\ At(Sq, -3) = 9
ASSUME 5 \in Dom(Id) /\ -1 \notin Dom(Id) /\ -1 \in Dom(Sq)
ASSUME At(Upd(Id, 2, 7), 2) = 7 /\ At(Upd(Id, 2, 7), 3) = 3
ASSUME Twice(Id, 4) = 4
ASSUME At([i \in Nat |-> i + 1], 3) = 4 /\ 0 \in Dom([i \in Nat |-> 0])
====
