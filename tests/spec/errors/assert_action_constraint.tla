---- MODULE assert_action_constraint ----
\* A failing Assert in an ACTION_CONSTRAINT exits 14, as TLC (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
AC == Assert(x' = 1, "boom")
====
INIT Init
NEXT Next
ACTION_CONSTRAINT AC
