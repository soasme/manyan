---- MODULE FragRecApp ----
\* A record's field, [a |-> S1, ...].a, where each Si is a set expression (SetE.recApp):
\* ref keeps SUBSET S unevaluated, in the record too. Outside has a function as the field.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Field == [a |-> SUBSET {n}, b |-> {n}].a = SUBSET {n}
Other == [a |-> SUBSET {n}, b |-> {n}].b = {n}
Member == {n} \in [a |-> SUBSET {n}].a
Outside == [a |-> [i \in Nat |-> i]].a[2] = 2
ASSUME [a |-> SUBSET {1}, b |-> Nat].a = SUBSET {1}
====
