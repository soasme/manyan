---- MODULE SameNameBad ----
\* open: Both
\* Dbl's a is its own, so Dbl(3) is 6, not 4.
EXTENDS SameNameP, SameNameB, SameNameC, TLAPS
THEOREM Both == Dbl(3) + Plus(1) = 7
  BY DEF Dbl, Plus, a
====
