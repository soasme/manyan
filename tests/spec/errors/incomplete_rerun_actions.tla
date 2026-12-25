---- MODULE incomplete_rerun_actions ----
\* A successor left incomplete: TLC reruns the actions only as far as its own, so
\* the Assert of a later one does not replace the behavior.
EXTENDS Naturals, TLC
VARIABLES p, q
Begin == p = 5 /\ q = 5
Move == \E k \in {1, 2} : IF k = 1 THEN q' = 6 ELSE p' = 6 /\ q' = Assert(FALSE, "second")
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
