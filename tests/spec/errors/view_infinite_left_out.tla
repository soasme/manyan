---- MODULE view_infinite_left_out ----
\* Manyan stores every variable, so refuses an infinite value the VIEW leaves
\* out, as a function over Int, and says that TLC does not (#400); a set such
\* as Int itself it keeps (#1221).
\* semantics: TLC passes this model, its states told apart by the VIEW alone.
EXTENDS Integers
VARIABLES offsets, hour
Start == offsets = [n \in Int |-> n] /\ hour = 9
Step == hour < 11 /\ hour' = hour + 1 /\ UNCHANGED offsets
Clock == hour
Sane == offsets[-5] = -5
====
INIT Start
NEXT Step
VIEW Clock
INVARIANT Sane
CHECK_DEADLOCK FALSE
