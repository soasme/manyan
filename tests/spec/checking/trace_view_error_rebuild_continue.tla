\* options: -workers 1 -continue
---- MODULE trace_view_error_rebuild_continue ----
\* Rebuilding the behavior to a successor the VIEW fails on, TLC generates
\* all of its action's successors first: a later one's error is the one it
\* reports (#1693).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 1 \/ x' = 1 + TRUE)
Inv == x < 1
Con == x <= 0
V == IF x = 1 THEN 1 \div 0 ELSE x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTRAINT Con
VIEW V
