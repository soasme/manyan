---- MODULE chain ----
EXTENDS Naturals
\* 6001 states in a line, then two that alternate: what is violated is seen
\* \* only at the end, and no state on the way is a state the behavior stops in.
VARIABLE x
Init == x = 0
Step == x < 6000 /\ x' = x + 1
Back == x = 6000 /\ x' = 5999
Spec == Init /\ [][Step \/ Back]_x /\ WF_x(Step \/ Back)
Ends == <>(x = 6000)
Rests == <>[](x = 6000)
Moves == []<><<x' # x>>_x
Climbs == <>[][x' > x]_x
====
SPECIFICATION Spec
PROPERTY Ends
PROPERTY Rests
PROPERTY Moves
PROPERTY Climbs
