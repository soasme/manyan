---- MODULE community_injective_record_set_empty ----
\* A field that is no set, after an empty one, is still what IsInjective of
\* the set of records compares, as TLC: a constant's too. (#1495)
EXTENDS Naturals, TLC, Functions
S == [p : {}, q : 2]
ASSUME PrintT(S)
ASSUME PrintT(IsInjective(S))
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
