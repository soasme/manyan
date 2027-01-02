---- MODULE apalache_guess_empty ----
\* Guess of an empty set has no element to take in explicit state.
EXTENDS Apalache
VARIABLE x
Init == x = Guess({})
Next == UNCHANGED x
====
INIT Init
NEXT Next
