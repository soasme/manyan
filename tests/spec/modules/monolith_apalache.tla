---- MODULE monolith_apalache ----
\* Apalache is built in as it was: a module of that name in the spec's own file does not replace it.
EXTENDS Naturals, Apalache
VARIABLE x
Init == x = Skolem(4)
Next == UNCHANGED x
Inv == x = 5
====
---- MODULE Apalache ----
EXTENDS Naturals
Skolem(a) == a + 1
====
INIT Init
NEXT Next
INVARIANT Inv
