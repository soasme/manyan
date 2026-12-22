---- MODULE RecMutual ----
\* A parameter of mutually recursive operators, primed in the other: SANY
\* rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE R(_, _), Q(_, _)
R(a, n) == IF n = 0 THEN FALSE ELSE Q(a, n - 1)
Q(b, n) == IF n = 0 THEN UNCHANGED b ELSE R(b, n - 1)
Next == (x < 2 /\ x' = x + 1) \/ R(x, 1)
====
