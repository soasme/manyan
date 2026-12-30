---- MODULE FcnLazyEqBad ----
\* FcnLazyEq's functions, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
Same(f, g) == f = g
ASSUME Id = [i \in 1 .. 3 |-> i] \/ Same(Id, [i \in 1 .. 3 |-> i]) \/ [i \in 1 .. 3 |-> i] = Id
  \/ Sq = [i \in 1 .. 2 |-> i * i] \/ ~(Id # [i \in 1 .. 3 |-> i])
====
