---- MODULE DivSum ----
\* open:
\* A common divisor of m and n is one of m and n - m: each quotient is made of the other two.
EXTENDS Integers, TLAPS
Divides(p, n) == \E q \in Int : n = p * q
THEOREM Common == \A i, m, n \in Int :
    (Divides(i, m) /\ Divides(i, n)) <=> (Divides(i, m) /\ Divides(i, n - m))
  BY DEF Divides
====
