\* options: -strict
\* semantics: TLC cannot check the formula; manyan-sem decides it
\* <><<A>>_v in a conjunct of the specification, as in a property: manyan-sem finds OK holds.
---- MODULE spec_conjunct_form ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
F == WF_x(Next) /\ <><<x' = 1>>_x
Spec == Init /\ [][Next]_x /\ (F)
OK == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY OK
CHECK_DEADLOCK FALSE
