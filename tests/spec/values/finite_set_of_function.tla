---- MODULE finite_set_of_function ----
\* IsFiniteSet of a function over an infinite set is TLC's error.
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == IsFiniteSet([n \in Nat |-> n + x])
====
INIT Init
NEXT Next
INVARIANT Inv
