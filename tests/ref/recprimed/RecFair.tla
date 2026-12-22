---- MODULE RecFair ----
\* A parameter of a recursive operator the subscript of WF: SANY rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
RECURSIVE R(_, _)
R(a, n) == IF n = 0 THEN WF_a(x' = x + 1) ELSE R(a, n - 1)
Prop == R(x, 1)
====
