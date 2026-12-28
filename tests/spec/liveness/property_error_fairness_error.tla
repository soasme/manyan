---- MODULE property_error_fairness_error ----
\* TLC adds the state to its temporal checks before it replays the step:
\* where an action property fails to evaluate on a step
\* and the fairness action fails there too, the call stack and the status are
\* the second error's (#852).
EXTENDS Naturals
VARIABLES door, log
Cap == [][door' \in 7]_door
Open == door' = 1 /\ log' = 1 \div door
Idle == door' = 2 /\ log' = log
Run == door = 0 /\ log = <<>> /\ [][Idle]_<<door, log>> /\ WF_<<door, log>>(Open)
Done == <>(door = 1)
====
SPECIFICATION Run
PROPERTY Done
PROPERTY Cap
