---- MODULE assert_invariant_continue ----
\* A failing Assert in an invariant with -continue: exit 14, as TLC.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == Assert(x = 0, "boom")
====
INIT Init
NEXT Next
INVARIANT Inv
\* options: -continue
