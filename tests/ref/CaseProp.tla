---- MODULE CaseProp ----
EXTENDS Naturals
VARIABLE x
N == 2
Init == x = 0
Next == x' = (x + 1) % 3
Prop == CASE FALSE -> []TRUE [] N > 1 -> [][x' = x]_x [] OTHER -> <>FALSE
Two == CASE TRUE -> []TRUE [] N > 1 -> <>FALSE
None == CASE FALSE -> []TRUE
Oth == CASE FALSE -> <>FALSE [] OTHER -> [](x \in 0..2)
====
