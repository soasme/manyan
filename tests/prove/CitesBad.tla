---- MODULE CitesBad ----
\* open: Halved
\* A false lemma stays open, and the theorem it proves is not proved alone.
EXTENDS Naturals, TLAPS

Half(n) == n \div 2

LEMMA Halved == ASSUME NEW n \in Nat PROVE Half(n + n) = n + 1
  BY DEF Half

THEOREM Two == ASSUME NEW m \in Nat PROVE Half(m + m) = m + 1
  BY Halved
\* A cited theorem's fact of `Half` applies to `k + k` with `Half` unfolded.
THEOREM Sum == ASSUME NEW k \in Nat PROVE Half((k + k) + (k + k)) = k + k + 1
<1> k + k \in Nat
  OBVIOUS
<1> QED
  BY Halved
\* A theorem that cites the open one and does not need it rests on no `sorry`
\* (`CitesBad.check.lean`).
THEOREM Free == ASSUME NEW i \in Nat PROVE i + 0 = i
  BY Halved
====
