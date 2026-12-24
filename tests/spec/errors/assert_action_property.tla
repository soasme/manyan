---- MODULE assert_action_property ----
\* A failing Assert in an action property exits 14, as TLC (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Prop == [][Assert(x = 0, "boom")]_x
====
INIT Init
NEXT Next
PROPERTY Prop
