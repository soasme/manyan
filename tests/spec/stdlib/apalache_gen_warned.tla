---- MODULE apalache_gen_warned ----
\* Gen is {} in explicit state, and says so once.
EXTENDS Apalache
VARIABLE x
Init == x = Gen(3)
Next == x' = Gen(1)
====
INIT Init
NEXT Next
