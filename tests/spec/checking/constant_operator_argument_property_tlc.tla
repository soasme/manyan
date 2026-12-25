---- MODULE constant_operator_argument_property_tlc ----
\* As a PROPERTY it is a constant, not a state predicate.
EXTENDS Naturals
VARIABLE x
Once(F(_), a) == F(a)
Init == x = 0
Next == UNCHANGED x
D == Once(LAMBDA h : h \/ x = 0, TRUE)
====
INIT Init
NEXT Next
PROPERTY D
