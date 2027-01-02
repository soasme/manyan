---- MODULE ShadowAssumeVar ----
\* A bound variable that redeclares a variable, which SANY refuses, in an ASSUME.
EXTENDS Naturals
VARIABLE x
ASSUME \E x : x = 3
====
