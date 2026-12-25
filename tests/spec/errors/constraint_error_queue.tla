\* An error in a state constraint stops the search with the states still
\* queued, as TLC reports them.
---- MODULE constraint_error_queue ----
EXTENDS Integers
VARIABLES level, tank
Begin == level = 0 /\ tank \in {"red", "green", "blue"}
Tick == level < 6 /\ level' = level + 2 /\ UNCHANGED tank
Within == 12 \div (4 - level) > 0
====
INIT Begin
NEXT Tick
CONSTRAINT Within
