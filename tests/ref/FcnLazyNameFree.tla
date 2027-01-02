---- MODULE FcnLazyNameFree ----
\* A LET operator's call on a function over Nat with a name as an argument is read as the LETs of its parameters
\* where the name is bound to a value: by a binder around the LET or between the LET and the call (exprs), or a
\* variable, which no definition of the module is named as.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Inv == LET At(f, k) == f[k] IN At([i \in Nat |-> i], n) = n
====
