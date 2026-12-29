---- MODULE DividesBad ----
\* open: Strict Other
\* A divisor may be the number itself, and m + 1 does not divide m.
EXTENDS Integers, TLAPS
Divides(p, n) == \E q \in Int : n = p * q
THEOREM Strict == \A m \in Nat \ {0} : \A i \in Nat : Divides(i, m) => i < m
  BY DEF Divides
THEOREM Other == \A m \in Nat \ {0} : Divides(m + 1, m)
  BY DEF Divides
====
