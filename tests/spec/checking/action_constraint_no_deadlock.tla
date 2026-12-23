---- MODULE action_constraint_no_deadlock ----
\* A state whose every step the action constraint forbids still has a
\* successor: it is not deadlocked.
EXTENDS Naturals
VARIABLE level
Init == level = 0
Next == level' = level + 1
NotPastTwo == level' <= 2
====
INIT Init
NEXT Next
ACTION_CONSTRAINT NotPastTwo
