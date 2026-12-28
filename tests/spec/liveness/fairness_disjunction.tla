---- MODULE fairness_disjunction ----
\* A specification whose fairness is a disjunction of two WF.
VARIABLES owl, moth
Init == owl = 0 /\ moth = 0
Hoot == owl = 0 /\ owl' = 1 /\ UNCHANGED moth
Flit == moth = 0 /\ moth' = 1 /\ UNCHANGED owl
Law == Init /\ [][Hoot \/ Flit]_<<owl, moth>> /\ (WF_<<owl, moth>>(Hoot) \/ WF_<<owl, moth>>(Flit))
Stirs == <>(owl = 1 \/ moth = 1)
Both == <>(owl = 1 /\ moth = 1)
====
SPECIFICATION Law
PROPERTY Stirs
PROPERTY Both
CHECK_DEADLOCK FALSE
