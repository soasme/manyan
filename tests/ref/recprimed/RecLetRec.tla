---- MODULE RecLetRec ----
\* A parameter of a LET RECURSIVE operator primed: SANY rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == LET RECURSIVE R(_, _)
            R(a, n) == IF n = 0 THEN UNCHANGED a ELSE R(a, n - 1)
        IN (x < 2 /\ x' = x + 1) \/ R(x, 1)
====
