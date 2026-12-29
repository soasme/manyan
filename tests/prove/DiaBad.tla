---- MODULE DiaBad ----
\* open: T
\* DiaP is reached twice, and the parameter of its F is named as a
\* definition of this module is.
EXTENDS DiaQ, DiaR, TLAPS
a == 5
THEOREM T == G(a) = 12 /\ H(a) = 7
  BY DEF G, H, F, a
====
