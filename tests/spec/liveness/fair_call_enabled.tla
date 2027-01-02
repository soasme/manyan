---- MODULE fair_call_enabled ----
\* ENABLED of a call with an argument in a property, and of one that
\* another call also reaches.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc(n) == x + n <= 4 /\ x' = x + n
Next == Inc(1) \/ Inc(2)
Spec == Init /\ [][Next]_x
Room == [](ENABLED Inc(1) <=> x <= 3) /\ [](ENABLED <<Inc(2)>>_x <=> x <= 2) /\ []((x = 4) => ~ENABLED Inc(1))
====
SPECIFICATION Spec
PROPERTY Room
CHECK_DEADLOCK FALSE
