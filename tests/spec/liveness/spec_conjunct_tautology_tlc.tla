---- MODULE spec_conjunct_tautology_tlc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
F == \E i \in {} : WF_x(Next)
Spec == Init /\ [][Next]_x /\ (F)
OK == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY OK
CHECK_DEADLOCK FALSE
