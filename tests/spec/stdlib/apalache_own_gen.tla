---- MODULE apalache_own_gen ----
\* Gen is what the Apalache.tla beside the spec defines, not the built-in module's: a module
\* the user supplies wins over the built-in one, and TLC agrees.
EXTENDS Apalache
VARIABLE x
Init == x = Gen(3)
Next == UNCHANGED x
Inv == x = {3}
====
INIT Init
NEXT Next
INVARIANT Inv
