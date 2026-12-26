---- MODULE spec_let_value ----
\* A LET's definition that is a numeral is its value, which TLC refuses as
\* a conjunct of a specification.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x /\ (LET n == 7 IN n)
====
SPECIFICATION Spec
