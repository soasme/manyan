---- MODULE apalache_gen_own ----
\* A Gen the spec's own Apalache.tla defines is that one: TLC has no Java for it, and nothing is said of the empty set.
EXTENDS Apalache
VARIABLE x
Init == x = Gen(3)
Next == UNCHANGED x
Inv == x = {3}
====
INIT Init
NEXT Next
INVARIANT Inv
