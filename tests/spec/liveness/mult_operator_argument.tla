---- MODULE mult_operator_argument ----
\* (tlc-015) An operator argument whose body multiplies a variable, applied
\* by an operator under <>: its level is the argument's, not the constant
\* level Naturals' a * b == TRUE gives.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Apply(Op(_), n) == Op(n)
L(k) == k * x = 0
Prop == <>Apply(L, 1)
====
SPECIFICATION Spec
PROPERTY Prop
