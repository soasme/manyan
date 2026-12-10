---- MODULE grid_print_wide ----
\* Print in the actions of many states of levels the workers expand, in a
\* constraint and in an invariant, to -userFile: the lines come out in
\* the order one process prints them.
\* options: -userFile user.txt
EXTENDS Naturals, TLC
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Up(v) == v < 20 /\ v' = v + 1
Note == IF (x + y + z) % 29 = 0 THEN Print(<<x, y, z>>, TRUE) ELSE TRUE
Cap == IF x = 5 /\ y = 5 THEN PrintT(<<"cap", z>>) ELSE TRUE
Inv == IF x = 9 /\ y = 11 /\ z = 10 THEN PrintT("inv") ELSE TRUE
Next == /\ Note
        /\ \/ Up(x) /\ UNCHANGED <<y, z>>
           \/ Up(y) /\ UNCHANGED <<x, z>>
           \/ Up(z) /\ UNCHANGED <<x, y>>
====
INIT Init
NEXT Next
CONSTRAINT Cap
INVARIANT Inv
CHECK_DEADLOCK FALSE
