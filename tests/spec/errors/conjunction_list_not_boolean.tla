---- MODULE conjunction_list_not_boolean ----
\* A junct of a bulleted list that is no Boolean, in TLC's words. (#860)
EXTENDS TLC
VARIABLE v
Start == v = 0
Step == UNCHANGED v
Q(x) == /\ x = 0
        /\ x
ASSUME PrintT(Q(0))
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
