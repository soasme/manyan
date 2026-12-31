---- MODULE FcnLazyEqOpen ----
\* A function ref keeps unevaluated equals itself in TLA+, but ref answers only that it cannot say, handed to an
\* operator (a function literal or a parameter is its own twin, `LazyWalk.lean`'s `selfEq`).
EXTENDS Integers
Id == [i \in Nat |-> i]
Same(f, g) == f = g
ASSUME Same(Id, Id)
====
