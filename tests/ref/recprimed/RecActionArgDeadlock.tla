---- MODULE RecActionArgDeadlock ----
\* RecActionArg with the deadlock check on: the model stops at x = 2, the ENABLED A of the recursive
\* operator R being the action it is passed, which R does not read: manyan-sem proof covers it.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE R(_, _)
R(A, n) == IF n = 0 THEN ENABLED A /\ A ELSE R(A, n - 1)
Next == x < 2 /\ R(x' = x + 1, 3)
====
