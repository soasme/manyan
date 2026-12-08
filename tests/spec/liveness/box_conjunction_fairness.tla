---- MODULE box_conjunction_fairness ----
\* (tlc-023) [](WF /\ WF), which is []WF /\ []WF: TLC's normal form keeps
\* the conjunction under [], and it rejects the formula.
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Prop == [](WF_x(Next) /\ WF_x(Next))
====
SPECIFICATION Spec
PROPERTY Prop
