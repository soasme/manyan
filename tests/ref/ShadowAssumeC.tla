---- MODULE ShadowAssumeC ----
\* A bound variable that redeclares a LET name, which SANY refuses: in an ASSUME.
EXTENDS Naturals
ASSUME LET x == 1 IN (CHOOSE x : x = 2) = 2
====
