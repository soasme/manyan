---- MODULE false_leads_to_undefined ----
\* (tlx-006) TLC takes a property apart before it checks it: FALSE ~> Q,
\* and [](FALSE => <>Q), leave no eventuality, so Q, undefined in every
\* state, is never evaluated.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P1 == FALSE ~> (<<TRUE>>[x] = TRUE)
P2 == [](FALSE ~> (<<TRUE>>[x] = TRUE))
P3 == [](FALSE => <>(<<TRUE>>[x] = TRUE))
====
SPECIFICATION Spec
PROPERTY P1 P2 P3
