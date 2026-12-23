---- MODULE UnnamedBad ----
\* open: Even_1
\* A false step of no label stays open, though the QED follows from it.
EXTENDS Naturals, TLAPS

Double(x) == x + x

THEOREM Even == ASSUME NEW n \in Nat PROVE Double(n) % 2 = 0
<1> Double(n) = 2 * n + 2
  BY DEF Double
<1> QED
  OBVIOUS
====
