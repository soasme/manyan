---- MODULE dfid_deadlock ----
\* -dfid searches depth-first from the initial state, to depth 2, then 3,
\* and so on: each iteration counts the states it generates again. A trace
\* is the depth-first search's stack, its states unlabeled.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next
