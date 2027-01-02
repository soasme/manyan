---- MODULE ShadowAssumeOk ----
\* A bound variable named otherwise than the LET name: no redeclaration.
EXTENDS Naturals
ASSUME LET x == 2 IN \E y \in {2} : y = x
====
