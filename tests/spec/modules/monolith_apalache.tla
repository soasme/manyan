---- MODULE monolith_apalache ----
\* As TLC, a module of the spec's own file named Apalache is read before the library's, which is no standard module of SANY's.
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
