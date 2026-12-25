---- MODULE action_property_error_rerun_continue ----
\* An action property that fails to evaluate: TLC reruns the step, Next and then each successor's property.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ \E y \in {1, 2, 3} : PrintT(<<"n", y>>) /\ x' = y /\ PrintT(<<"m", y>>)
Spec == Init /\ [][Next]_x
P == [][PrintT("act") /\ (x' = 1 \/ 1 < "a")]_x
====
SPECIFICATION Spec
PROPERTY P
\* options: -deadlock -continue
