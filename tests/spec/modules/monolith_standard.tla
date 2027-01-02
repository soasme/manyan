---- MODULE monolith_standard ----
\* A module of the spec's own file does not replace a standard operator TLC implements natively (Len), as TLC.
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
