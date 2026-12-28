---- MODULE Act ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = (x + 1) % 3 /\ y' = y
B == y' = (y + 1) % 2 /\ UNCHANGED x
Next == A \/ B
Spec == Init /\ [][Next]_<<x, y>>
Inv1 == x \in 0..2 /\ y \in 0..1
Inv4 == (x = 0) => ~ENABLED <<A>>_x \/ TRUE
Pr1 == [][x' \in 0..2]_<<x, y>>
Pr2 == []<><<A>>_<<x, y>> \/ ~[]<>(x = 0)
Pr3 == [][UNCHANGED <<x, y>> \/ A \/ B]_<<x, y>>
Pr4 == [][x' = x \/ x' = (x + 1) % 3]_x
Pr5 == [][y' = (y + 1) % 2 \/ UNCHANGED y]_<<x, y>>
Pr6 == [][(x + y)' = x' + y']_<<x, y>>
Pr7 == [][UNCHANGED (x + y) => UNCHANGED <<x, y>> \/ TRUE]_<<x, y>>
Pr8 == [][[A]_<<x, y>>]_<<x, y>>
Pr9 == [][<<A>>_<<x, y>> => x' # x]_<<x, y>>
====
