---- MODULE Zeros ----
\* open:
\* A step label of leading zeros, cited by it, apart from the one without.
EXTENDS Naturals, TLAPS
THEOREM Zeros == \A n \in Nat : n + 0 = n
<1>0. 1 = 1
  OBVIOUS
<1>00. \A n \in Nat : n + 0 = n
  OBVIOUS
<1> QED
  BY <1>00
====
