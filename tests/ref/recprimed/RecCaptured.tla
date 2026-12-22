---- MODULE RecCaptured ----
\* A LET RECURSIVE operator that primes a name it captures, not its own
\* parameter: SANY accepts it.
EXTENDS Integers
VARIABLE x
Init == x = 0
Step(a) == LET RECURSIVE R(_)
               R(n) == IF n = 0 THEN a' = a + 1 ELSE R(n - 1)
           IN R(1)
Next == x < 2 /\ Step(x)
====
