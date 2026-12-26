---- MODULE FcnLazyOps ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, bound to
\* a definition: applied, under DOMAIN, EXCEPT, and = with a function written out.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
ASSUME Id[3] = 3 /\ Sq[-3] = 9
ASSUME 5 \in DOMAIN Id /\ -1 \notin DOMAIN Id
ASSUME [Id EXCEPT ![2] = 7][2] = 7 /\ [Id EXCEPT ![2] = 7][3] = 3
ASSUME [Id EXCEPT ![-1] = 7][5] = 5 /\ -1 \notin DOMAIN [Id EXCEPT ![-1] = 7]
ASSUME [Id EXCEPT ![4] = @ * 10, ![5] = @ + 1][4] = 40
ASSUME [[i \in Nat |-> [j \in Nat |-> i + j]] EXCEPT ![1][2] = 0][1][3] = 4
ASSUME Id # [i \in 1 .. 2 |-> i] /\ ~(Sq = [i \in 1 .. 3 |-> i * i])
====
