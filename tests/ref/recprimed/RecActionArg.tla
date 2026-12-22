---- MODULE RecActionArg ----
\* An action as the argument of a recursive operator, in ENABLED and [A]_x:
\* not primed, as SANY reads it, which accepts it.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE R(_, _)
R(A, n) == IF n = 0 THEN ENABLED A /\ [A]_x /\ A ELSE R(A, n - 1)
Next == x < 2 /\ R(x' = x + 1, 1)
====
