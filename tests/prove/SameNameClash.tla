---- MODULE SameNameClash ----
\* rejects: a, which Dbl binds where SameNameClash has it already
\* A parameter named as a definition in scope, SameNameA reached twice.
EXTENDS SameNameB, SameNameC, TLAPS
Dbl(a) == a + a
THEOREM Both == Dbl(3) + Plus(1) = 9
  BY DEF Dbl, Plus, a
====
