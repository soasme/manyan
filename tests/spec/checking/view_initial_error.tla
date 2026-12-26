---- MODULE view_initial_error ----
\* As view_initial_post, where the invariant is no boolean.
\* options: -view -deadlock
EXTENDS Integers
VARIABLE x, y
Init == x = 0 /\ y = 1
Next == UNCHANGED <<x, y>>
Inv == x + 1
Post == FALSE
View == <<y, x>>
====
INIT Init
NEXT Next
INVARIANT Inv
VIEW View
