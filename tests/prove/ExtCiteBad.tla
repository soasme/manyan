---- MODULE ExtCiteBad ----
\* open: Halved
\* A false theorem of the module it extends stays open, and the theorem that
\* cites it is not proved alone.
EXTENDS ExtBaseBad

THEOREM Two == ASSUME NEW m \in Nat PROVE Half(m + m) = m + 1
  BY Halved
====
