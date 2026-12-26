---- MODULE config_value_invariant ----
\* A value the configuration gives a definition is its value everywhere:
\* an invariant that is 9 is a configuration error, as in TLC (#823).
VARIABLE v
Start == v = 0
Step == UNCHANGED v
Ok == v = 1
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
INVARIANT Ok
CONSTANT Ok = 9
