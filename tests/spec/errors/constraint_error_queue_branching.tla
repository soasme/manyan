\* The same where a state has two successors, one of which fails the constraint.
---- MODULE constraint_error_queue_branching ----
EXTENDS Naturals
VARIABLE rung
Begin == rung = 1
Move == rung' \in {rung * 2, rung * 3} /\ rung < 20
Within == rung < 4 \/ rung % (rung - rung) = 0
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
CONSTRAINT Within
