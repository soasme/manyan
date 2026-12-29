---- MODULE FragTupleApp ----
\* A tuple's element, <<S1, ..., Sk>>[i], where each Si is a set expression (SetE.tupleApp):
\* ref keeps SUBSET S unevaluated, in the tuple too. Outside has a function as the element.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
First == <<SUBSET {n}, {n}>>[1] = SUBSET {n}
Second == <<{n}, SUBSET {n}>>[2] = SUBSET {n}
Member == {n} \in <<SUBSET {n}>>[1]
Outside == <<[i \in Nat |-> i]>>[1][2] = 2
ASSUME <<Nat, SUBSET {1}>>[2] = SUBSET {1}
====
