---- MODULE ExceptSelfKeyPlus ----
\* ExceptSelfKey's near miss: the value is `@ + 1`, not `@`, so the EXCEPT is not the function itself.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![n] = @ + 1][1][n] = n + 1
====
