---- MODULE RecLetCall ----
\* A parameter of a recursive operator passed to a LET operator that primes
\* it: SANY rejects it.
EXTENDS Integers
VARIABLE x
Init == x = 0
RECURSIVE R(_, _)
R(a, n) == LET P(b) == b' = b + 1 IN IF n = 0 THEN P(a) ELSE R(a, n - 1)
Next == x < 2 /\ R(x, 1)
====
