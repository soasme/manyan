---- MODULE FcnLazyNameOp ----
\* FcnLazyNameFree's near miss: the name argument is an operator of the module, which is not a name bound to a value,
\* so the call is not read as the LETs of its parameters and the invariant is not proved.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Two == 2
Inv == LET At(f, k) == f[k] IN At([i \in Nat |-> i], Two) = 2
====
