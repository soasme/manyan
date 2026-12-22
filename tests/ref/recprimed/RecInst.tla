---- MODULE RecInst ----
\* A parameter of a recursive operator passed to an instance's operator that
\* primes it: SANY rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
I(v) == INSTANCE RecInstN
RECURSIVE R(_, _)
R(a, n) == IF n = 0 THEN I(a)!Step ELSE R(a, n - 1)
Next == x < 2 /\ R(x, 1)
====
