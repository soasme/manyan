---- MODULE RecCall ----
\* A parameter of a recursive operator passed to an operator that primes it:
\* SANY rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
P(b) == b' = b + 1
RECURSIVE R(_, _)
R(a, n) == IF n = 0 THEN P(a) ELSE R(a, n - 1)
Next == x < 2 /\ R(x, 1)
====
