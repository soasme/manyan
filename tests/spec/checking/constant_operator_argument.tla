---- MODULE constant_operator_argument ----
\* TLC's level bound adds nothing for an operator argument: Inv is a constant to it, and warned of.
\* semantics: Inv names x through the LAMBDA, so it is state-level. TLC: constant_operator_argument_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Once(F(_), a) == F(a)
Init == x = 0
Next == UNCHANGED x
Inv == Once(LAMBDA h : h \/ x = 0, TRUE)
====
INIT Init
NEXT Next
INVARIANT Inv
