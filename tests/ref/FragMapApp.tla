---- MODULE FragMapApp ----
\* A function applied, [x \in S |-> e][a], where e is a set expression (SetE.mapApp): over an
\* enumerated S, and over Nat, which ref keeps unevaluated. Outside has a function over Nat as the value, which ref keeps unevaluated.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Enumerated == [k \in 1 .. 3 |-> SUBSET {k}][n] = SUBSET {n}
OverNat == [k \in Nat |-> SUBSET {k}][n] = SUBSET {n}
Pairs == [k \in 1 .. 3 |-> {k} \cup {n}][n] = {n}
Outside == [k \in 1 .. 3 |-> [i \in Nat |-> i]][n][2] = 2
ASSUME [k \in 1 .. 3 |-> SUBSET {k}][2] = SUBSET {2}
====
