---- MODULE Divides ----
\* open:
\* A number divides itself (the witness is 1), and a divisor in `Nat` of a positive number is no larger.
EXTENDS Integers, TLAPS
Divides(p, n) == \E q \in Int : n = p * q
THEOREM Self == \A m \in Nat \ {0} : Divides(m, m)
  BY DEF Divides
THEOREM Bound == \A m \in Nat \ {0} : \A i \in Nat : Divides(i, m) => i <= m
  BY DEF Divides
====
