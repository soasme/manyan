---- MODULE apalache_gen_refused ----
\* Gen needs a type, which explicit state has none of: the check says so.
EXTENDS Naturals, Apalache
VARIABLE x
Init == x \in 0..1
Next == x' = Gen(3)
====
INIT Init
NEXT Next
