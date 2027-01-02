---- MODULE ShadowAssumeLate ----
\* A bound variable named as a variable declared after the ASSUME, which SANY accepts.
EXTENDS Naturals
ASSUME \E x \in {3} : x = 3
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
