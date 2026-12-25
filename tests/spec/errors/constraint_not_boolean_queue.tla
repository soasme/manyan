\* A state constraint that is no boolean is TLC's error, with the states
\* still queued and its empty call stack.
---- MODULE constraint_not_boolean_queue ----
EXTENDS Integers
VARIABLES level, tank
Begin == level = 0 /\ tank \in {"red", "green", "blue"}
Tick == level < 6 /\ level' = level + 2 /\ UNCHANGED tank
Within == IF level < 4 THEN TRUE ELSE 7
====
INIT Begin
NEXT Tick
CONSTRAINT Within
