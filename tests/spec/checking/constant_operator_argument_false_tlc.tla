---- MODULE constant_operator_argument_false_tlc ----
\* FALSE without reading a state, it is a constant that is FALSE.
EXTENDS Naturals
VARIABLE x
Once(F(_), a) == F(a)
Init == x = 0
Next == UNCHANGED x
D == Once(LAMBDA h : h /\ x = 0, FALSE)
====
INIT Init
NEXT Next
INVARIANT D
