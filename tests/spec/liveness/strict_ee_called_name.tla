---- MODULE strict_ee_called_name ----
\* semantics: TLC cannot check \EE
\* A violated \EE property behind an operator call is named as the PROPERTY.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
E(k) == \EE h : (h = k) /\ [](h = x)
PE == E(7)
====
SPECIFICATION Spec
PROPERTY PE
\* options: -strict
