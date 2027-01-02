---- MODULE ShadowAssumeA ----
\* A bound variable that redeclares a LET name, which SANY refuses: in an ASSUME.
EXTENDS Naturals
ASSUME LET x == 2 IN \E x : x = 3
====
