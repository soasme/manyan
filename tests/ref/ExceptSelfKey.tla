---- MODULE ExceptSelfKey ----
\* ExceptSelf's near miss: a key that is a variable, which the rewrite leaves to be read (and, where it is
\* undefined, to be an error), so the invariant is not proved.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![n] = @][1][n] = n
====
