---- MODULE monolith_standard ----
\* SANY reads a standard module (Sequences) from its own path, before a module of the spec's file of that name.
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = Len(<<1>>)
Next == UNCHANGED x
Inv == x = 42
====
---- MODULE Sequences ----
Len(s) == 42
====
INIT Init
NEXT Next
INVARIANT Inv
