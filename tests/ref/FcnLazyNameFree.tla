---- MODULE FcnLazyNameFree ----
\* A LET operator's call on a function over Nat with a name as an argument is read as the LETs of its parameters
\* where a binder around the LET or between the LET and the call has bound the name (exprs): a variable is not one, as a
\* definition of the module could be an operator of its name, so the invariant is not proved.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == LET At(f, k) == f[k] IN At([i \in Nat |-> i], n) = n
====
