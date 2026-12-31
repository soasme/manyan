---- MODULE FcnLazyCall ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, passed to operators that
\* apply it where the operator reads it: at the index of another application, passed on to a second
\* operator, and returned as a function. Same applies nothing to its argument, which stays unread.
EXTENDS Integers
Id == [i \in Nat |-> i]
Sq == [i \in Int |-> i * i]
Pick(f, g, k) == g[f[k]]
Nest(f, k) == Pick(f, f, k)
Mk(k) == [i \in Nat |-> i + k]
Same(f) == f = f
ASSUME Pick(Id, Id, 2) = 2 /\ Pick(Sq, Sq, -2) = 16
ASSUME Nest(Id, 3) = 3
ASSUME Mk(2)[3] = 5 /\ Pick(Mk(1), Id, 2) = 3
ASSUME Same(Id)
====
