---- MODULE box_forall_fairness ----
\* (tlc-023) [](\A q \in S : WF), S of two elements, is a conjunction under
\* [] too: rejected, where one element is not.
EXTENDS Integers
VARIABLE x
Next == x' = 1 - x
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Prop == [](\A q \in {1, 2}: WF_x(Next))
====
SPECIFICATION Spec
PROPERTY Prop
