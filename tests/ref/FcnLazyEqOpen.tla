---- MODULE FcnLazyEqOpen ----
\* A function ref keeps unevaluated equals itself in TLA+, but ref answers only that it cannot say, handed to an
\* operator (a function literal is its own twin, `LazyRep.lean`'s `fcnLit`).
EXTENDS Integers
Id == [i \in Nat |-> i]
Same(f, g) == f = g
ASSUME Same(Id, Id)
====
