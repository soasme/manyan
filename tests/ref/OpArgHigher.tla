---- MODULE OpArgHigher ----
\* An operator that takes an operator, passed as an argument: Pick applies
\* its own operator parameter Q only where y <= 0, which Apply never reaches.
EXTENDS Naturals
VARIABLE x
Pick(Q(_), y) == IF y > 0 THEN y ELSE Q(y)
Apply(F(_, _), a, b) == F(a, b)
Init == x = 0
Next == x < 3 /\ x' = x + Apply(Pick, 1, 2) - 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Inv == x \in 0..3
Moves == <>(x = 3)
====
