---- MODULE DiaLet ----
\* rejects: a module reached twice that one list of definitions does not mean
\* DiaLP is reached twice, and a LET of it has a parameter named as a
\* definition of this module is: once? does not accept that, and the file
\* is refused, not written to fail.
EXTENDS DiaLQ, DiaLR, TLAPS
y == 3
THEOREM T == Gl = 4 /\ Hl = 3
  BY DEF Gl, Hl, Fl, y
====
