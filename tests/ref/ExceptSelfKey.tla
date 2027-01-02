---- MODULE ExceptSelfKey ----
\* ExceptSelf with a key that is a variable, which is bound to a value: the EXCEPT is the function itself.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![n] = @][1][n] = n
====
