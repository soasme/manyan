---- MODULE CaseAgree ----
EXTENDS Naturals
VARIABLE x
N == 2
Init == x = 0
Next == x' = (x + 1) % 3
Agree == CASE N > 1 -> [](x \in 0..2) [] N > 0 -> [](x \in 0..2)
AgreeBad == CASE N > 1 -> <>(x = 5) [] N > 0 -> <>(x = 5)
AgreeOth == CASE N > 1 -> []TRUE [] N > 0 -> []TRUE [] OTHER -> <>FALSE
Differ == CASE N > 1 -> []TRUE [] N > 0 -> <>FALSE
====
