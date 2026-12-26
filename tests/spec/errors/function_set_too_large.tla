---- MODULE function_set_too_large ----
\* A function set past the bound on a set's size, in TLC's words. (#860)
EXTENDS Naturals
VARIABLE v
Start == v = 0
Step == UNCHANGED v
ASSUME \E row \in [{"a", "b", "c", "d"} -> 0 .. 199] : row["a"] = 300
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
