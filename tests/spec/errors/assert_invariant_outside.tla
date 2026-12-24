---- MODULE assert_invariant_outside ----
\* A failing Assert in an invariant, on a state outside the CONSTRAINT:
\* exit 14, as TLC (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == Assert(x = 0, "boom")
Con == x <= 0
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Con
