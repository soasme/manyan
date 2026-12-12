---- MODULE ActEnabled ----
\* ENABLED in the action of [A]_v and <<A>>_v: each step increments,
\* or happens where no increment can.
EXTENDS Naturals
VARIABLE x
Inc == x < 3 /\ x' = x + 1
Reset == x = 3 /\ x' = 0
Init == x = 0
Next == Inc \/ Reset
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Step == [][Inc \/ ~ENABLED Inc]_x
Again == []<><<Reset \/ ENABLED Reset>>_x
====
