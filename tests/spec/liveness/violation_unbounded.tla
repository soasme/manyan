---- MODULE violation_unbounded ----
\* semantics: TLC checks by the clock and stops at another state: only its
\* counts and trace differ.
\* A state space without end, where a fair behavior goes back and forth
\* below the goal: the property is checked during the search, and fails.
EXTENDS Integers
VARIABLE height
Ground == height = 0
Climb == height' = height + 1
Slip == height > 0 /\ height' = height - 1
Hill == Ground /\ [][Climb \/ Slip]_height /\ WF_height(Climb)
Top == <>(height = 3)
====
SPECIFICATION Hill
PROPERTY Top
