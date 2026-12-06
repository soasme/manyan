---- MODULE print_tableau_again ----
\* Where its graph of a property meets a state anew, TLC tests the
\* literals of the tableau nodes after it on the state, then generates
\* its successors again and tests them on each: each property's
\* conditions print again in its turn, between Next's prints.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 1
Next == l < 3 /\ l' = l + 1 /\ PrintT(<<"step", l>>)
Spec == Init /\ [][Next]_l
P == [](l <= 3 => [](PrintT(<<"P", l>>) /\ l > 0))
Q == [](l <= 2 => [](PrintT(<<"Q", l>>) /\ l > 0))
====
SPECIFICATION Spec
PROPERTY P Q
CHECK_DEADLOCK FALSE
