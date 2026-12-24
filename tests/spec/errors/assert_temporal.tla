---- MODULE assert_temporal ----
\* A failing Assert in a temporal property TLC evaluates on each state:
\* exit 14, as TLC (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>[]Assert(x < 1, "boom")
====
SPECIFICATION Spec
PROPERTY Prop
