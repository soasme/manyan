---- MODULE ExceptSelfKeyOp ----
\* ExceptSelfKey's near miss: the key is an operator of the module, which is no name bound to a value, so the
\* EXCEPT is left as it is and the invariant is not proved.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Two == 2
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![Two] = @][1][n] = n
====
