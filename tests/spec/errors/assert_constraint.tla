---- MODULE assert_constraint ----
\* A failing Assert in a CONSTRAINT exits 14, as TLC (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Con == Assert(x = 0, "boom")
====
INIT Init
NEXT Next
CONSTRAINT Con
