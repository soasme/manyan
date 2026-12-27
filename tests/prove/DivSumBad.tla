---- MODULE DivSumBad ----
\* open: Common
\* ... but not of m and n + 1: 2 divides 2 and 4, not 2 and 5.
EXTENDS Integers, TLAPS
Divides(p, n) == \E q \in Int : n = p * q
THEOREM Common == \A i, m, n \in Int :
    (Divides(i, m) /\ Divides(i, n)) <=> (Divides(i, m) /\ Divides(i, n + 1))
  BY DEF Divides
====
