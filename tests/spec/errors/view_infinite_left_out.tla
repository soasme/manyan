---- MODULE view_infinite_left_out ----
\* Manyan stores every variable, so refuses an infinite value the VIEW leaves
\* out whose definition reads a variable, and says that TLC does not (#400);
\* one of a constant definition it keeps (values/view_closures_left_out).
\* semantics: TLC passes this model, its states told apart by the VIEW alone.
EXTENDS Integers
VARIABLES offsets, hour
Start == hour = 9 /\ offsets = [n \in Int |-> n + hour]
Step == hour < 11 /\ hour' = hour + 1 /\ UNCHANGED offsets
Clock == hour
Sane == offsets[-5] = 4
====
INIT Start
NEXT Step
VIEW Clock
INVARIANT Sane
CHECK_DEADLOCK FALSE
