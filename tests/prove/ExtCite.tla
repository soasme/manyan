---- MODULE ExtCite ----
\* open:
\* A `BY` of a theorem of the module it extends cites it, as of its own module,
\* and the module's own unnamed theorem is numbered as in the module alone: `thm2`.
EXTENDS ExtBase

THEOREM Two == ASSUME NEW m \in Nat PROVE Half(m + m) = m
  BY Halved
THEOREM ASSUME NEW j \in Nat PROVE j + 0 = j
  OBVIOUS
====
