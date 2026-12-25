---- MODULE Cites ----
\* open:
\* A `BY` of an earlier theorem of the module by its name cites it.
EXTENDS Naturals, TLAPS

Half(n) == n \div 2

LEMMA Halved == ASSUME NEW n \in Nat PROVE Half(n + n) = n
  BY DEF Half

THEOREM Two == ASSUME NEW m \in Nat PROVE Half(m + m) = m
  BY Halved
\* A cited theorem's fact of `Half` applies to `k + k` with `Half` unfolded.
THEOREM Sum == ASSUME NEW k \in Nat PROVE Half((k + k) + (k + k)) = k + k
<1> k + k \in Nat
  OBVIOUS
<1> QED
  BY Halved
\* `USE` of a theorem gives its fact to the steps after it.
THEOREM Used == ASSUME NEW j \in Nat PROVE Half(j + j) = j
<1> USE Halved
<1> QED
  OBVIOUS
====
