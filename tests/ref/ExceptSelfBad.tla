---- MODULE ExceptSelfBad ----
\* ExceptSelf's near miss: a wrong claim about the same function, which the rewrite does not make true.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![1] = @][1][n] = n + 1
====
