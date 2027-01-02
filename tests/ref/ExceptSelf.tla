---- MODULE ExceptSelf ----
\* `[f EXCEPT ![k] = @]` of a function written as a function, a record or a tuple, with a key that is a number
\* or a string, is `f`, where ref keeps a function over Nat unevaluated, whether or not `k` is in its domain.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Fcn == [i \in Nat |-> i]
InvTuple == [<<[i \in Nat |-> i]>> EXCEPT ![1] = @][1][n] = n
InvRecord == [[a |-> [i \in Nat |-> i]] EXCEPT !.a = @].a[n] = n
InvOutside == [<<[i \in Nat |-> i]>> EXCEPT ![7] = @][1][n] = n
InvFcn == [[i \in Nat |-> i] EXCEPT ![2] = @][n] = n
====
