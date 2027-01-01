---- MODULE RecActionArgDeadlock ----
\* RecActionArg with the deadlock check on: the model stops at x = 2, and the ENABLED A and [A]_x of the
\* recursive operator R read the action it is passed, not primed, as SANY reads it.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE R(_, _)
R(A, n) == IF n = 0 THEN ENABLED A /\ [A]_x /\ A ELSE R(A, n - 1)
Next == x < 2 /\ R(x' = x + 1, 1)
====
