---- MODULE fairness_subscript_call ----
\* A fairness subscript that is a call, WF_Op(x)(A): as SANY, the name
\* takes the arguments before the action's, and TLC evaluates it.
EXTENDS Naturals, Sequences
VARIABLE x
Id(v) == v
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_Id(x)(Next) /\ SF_Id(<<x>>)(Next)
Bad == WF_Head(<<>>)(Next)
Prop == []<>(x = 2) /\ Bad
====
SPECIFICATION Spec
PROPERTY Prop
