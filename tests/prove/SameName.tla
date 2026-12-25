---- MODULE SameName ----
\* open:
\* A module reached twice beside a parameter named as a definition.
EXTENDS SameNameP, SameNameB, SameNameC, TLAPS
THEOREM Both == Dbl(3) + Plus(1) = 9
  BY DEF Dbl, Plus, a
====
