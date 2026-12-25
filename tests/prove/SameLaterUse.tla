---- MODULE SameLaterUse ----
\* open:
\* SameLater reached twice.
EXTENDS SameLaterB, SameLaterC, TLAPS
THEOREM Both == Dbl(3) + Plus(1) = 9
  BY DEF Dbl, Plus, a
====
