\* Under a VIEW, fairness's action is taken on each successor as generated:
\* an error on one the view merges is TLC's, though the states kept raise
\* none (#1535).
---- MODULE view_merged_fair_step ----
EXTENDS Integers
VARIABLES y, z
vars == <<y, z>>
Init == y = [a |-> 0, b |-> 1] /\ z = 2
A1 == y' = [y EXCEPT !.a = z] /\ UNCHANGED z
A2 == y' = [b |-> "x", a |-> 2] /\ UNCHANGED z
Next == A1 \/ A2
Spec == Init /\ [][Next]_vars /\ WF_vars(A1)
Prop == <>(z = 2)
V == z
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
VIEW V
