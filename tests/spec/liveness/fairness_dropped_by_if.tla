---- MODULE fairness_dropped_by_if ----
\* A fairness condition chosen by an IF over a constant: the ELSE branch.
EXTENDS Naturals
CONSTANT Keen
VARIABLE tide
Init == tide = 0
Rise == tide < 3 /\ tide' = tide + 1
Law == Init /\ [][Rise]_tide /\ IF Keen THEN WF_tide(Rise) ELSE TRUE
Full == <>(tide = 3)
====
CONSTANT Keen = FALSE
SPECIFICATION Law
PROPERTY Full
CHECK_DEADLOCK FALSE
