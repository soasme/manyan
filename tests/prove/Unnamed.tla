---- MODULE Unnamed ----
\* open:
\* A step of no label of its own, `<1>`, is a fact the steps after it use.
EXTENDS Naturals, TLAPS

Double(x) == x + x

THEOREM Even == ASSUME NEW n \in Nat PROVE Double(n) % 2 = 0
<1> Double(n) = 2 * n
  BY DEF Double
<1> QED
  OBVIOUS
====
