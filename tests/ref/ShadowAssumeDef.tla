---- MODULE ShadowAssumeDef ----
\* A bound variable that redeclares a definition, which SANY refuses, in an ASSUME.
EXTENDS Naturals
x == 2
ASSUME \E x : x = 3
====
