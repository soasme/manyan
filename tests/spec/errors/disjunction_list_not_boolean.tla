---- MODULE disjunction_list_not_boolean ----
\* A junct of a bulleted list that is no Boolean, in TLC's words. (#860)
EXTENDS TLC
VARIABLE v
Start == v = 0
Step == UNCHANGED v
ASSUME \/ FALSE
       \/ "w"
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
