---- MODULE UnnamedBad ----
\* open: Even_1 Free_1
\* A false step of no label stays open, though the QED follows from it.
EXTENDS Naturals, TLAPS

Double(x) == x + x

THEOREM Even == ASSUME NEW n \in Nat PROVE Double(n) % 2 = 0
<1> Double(n) = 2 * n + 2
  BY DEF Double
<1> QED
  OBVIOUS
\* Nor does a theorem whose QED needs no open step of no label rest on it
\* (`UnnamedBad.check.lean`).
THEOREM Free == ASSUME NEW n \in Nat PROVE n + 0 = n
<1> n = n + 1
  OBVIOUS
<1> QED
  OBVIOUS
====
