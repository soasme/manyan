---- MODULE FcnLazyEq ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, compared with =
\* and #: with a function written out, and handed to an operator that compares.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
Same(f, g) == f = g
ASSUME Id # [i \in 1 .. 3 |-> i] /\ ~(Id = [i \in 1 .. 3 |-> i])
ASSUME [i \in 1 .. 3 |-> i] # Id /\ Sq # [i \in 1 .. 2 |-> i * i]
ASSUME ~Same(Id, [i \in 1 .. 3 |-> i]) /\ ~Same([i \in 1 .. 3 |-> i], Sq)
====
