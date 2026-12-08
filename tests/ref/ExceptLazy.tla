---- MODULE ExceptLazy ----
\* [f EXCEPT ![k] = e] of a function on an infinite set, kept unevaluated:
\* e at k, f's value elsewhere, f itself where k is outside its domain.
EXTENDS Integers, FiniteSets
Id == [i \in Nat |-> i]
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
sum[i, j \in Int] == i + j
ASSUME [Id EXCEPT ![2] = 7][2] = 7 /\ [Id EXCEPT ![2] = 7][3] = 3
ASSUME [Id EXCEPT ![-1] = 7][5] = 5 /\ -1 \notin DOMAIN [Id EXCEPT ![-1] = 7]
ASSUME [Id EXCEPT ![4] = @ * 10, ![5] = @ + 1][4] = 40 /\ [Id EXCEPT ![4] = @ * 10, ![5] = @ + 1][5] = 6
ASSUME [[i \in Nat |-> [j \in Nat |-> i + j]] EXCEPT ![1][2] = 0][1][2] = 0
ASSUME [[i \in Nat |-> [j \in Nat |-> i + j]] EXCEPT ![1][2] = 0][1][3] = 4
ASSUME [fact EXCEPT ![0] = 5][3] = 6 /\ [fact EXCEPT ![0] = 5][0] = 5
ASSUME [sum EXCEPT ![1, 2] = 0][1, 2] = 0 /\ [sum EXCEPT ![1, 2] = 0][2, 1] = 3
ASSUME ~IsFiniteSet(Int \X {1}) /\ ~IsFiniteSet(Nat \X Int \X {"a", "b"})
====
