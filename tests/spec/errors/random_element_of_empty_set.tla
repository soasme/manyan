---- MODULE random_element_of_empty_set ----
\* TLC's RandomElement({}) is a Java exception. (#860)
EXTENDS TLC, Naturals
VARIABLE v
Start == v = 0
Step == UNCHANGED v
ASSUME PrintT(RandomElement({}))
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
