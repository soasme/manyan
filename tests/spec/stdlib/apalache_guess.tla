---- MODULE apalache_guess ----
\* Guess takes an element of the set; a set of one has the one.
EXTENDS Naturals, Apalache
VARIABLE x
Init == x = Guess({3})
Next == x' = Guess({x, x + 1}) /\ x < 5
Inv == Guess({1, 2, 3}) \in {1, 2, 3} /\ Guess({x}) = x /\ x \in 3..5
====
INIT Init
NEXT Next
INVARIANT Inv
