---- MODULE RecFrame ----
\* A parameter of a recursive operator primed, UNCHANGED v: SANY rejects it
\* ("Argument 1 of recursive operator Frame is primed"), as TLC does.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE Frame(_, _)
Frame(v, n) == IF n = 0 THEN UNCHANGED v ELSE Frame(v, n - 1)
Next == (x < 2 /\ x' = x + 1) \/ Frame(x, 1)
====
