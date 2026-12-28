\* As view_merged_fair_step, where the merged step's value fails in the
\* subscript vars: TLC prints only the behavior (#1535).
---- MODULE view_merged_fair_step_vars ----
EXTENDS Integers
VARIABLES y, z
vars == <<y, z>>
Init == y = 0 /\ z = 2
A1 == y' = 1 + y /\ UNCHANGED z
A2 == y' = TRUE /\ UNCHANGED z
Next == A1 \/ A2
Spec == Init /\ [][Next]_vars /\ WF_vars(A1)
Prop == <>(z = 2)
V == z
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
VIEW V
