---- MODULE prefix_minus_comma ----
\* -(e) is prefix minus though e holds a comma of a bound or a RECURSIVE
\* list, or a subscript before a later comma (sany-003).
EXTENDS Integers
CONSTANT S
VARIABLE x
A == -(IF \A a, b \in S : a = b THEN 1 ELSE 0)
B == -(LET RECURSIVE F(_), G(_) F(n) == n G(n) == n IN F(1))
C == <<-(IF ENABLED [x' = 1]_x THEN 1 ELSE 0), 2>>
D == \A a, b \in {1} : a = b
====
