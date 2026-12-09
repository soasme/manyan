---- MODULE property_recursion_unending ----
\* A property defined through a recursion whose IF never ends it: TLC
\* overflows its stack building the tableau. Manyan crashed there.
EXTENDS Integers
VARIABLE x
x0 == <<x>>
RECURSIVE R(_)
R(n) == IF n < 0 THEN TRUE ELSE [][x' = x]_x0 /\ R(n + 1)
Prop == R(0)
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
PROPERTY Prop
