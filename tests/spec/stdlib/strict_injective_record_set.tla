---- MODULE strict_injective_record_set ----
\* A set of records is no function: -strict refuses what TLC answers. (#827)
\* options: -strict
\* semantics: a set of records is not a function, so IsInjective of one is
\* an error; TLC takes it for the record from field to set.
EXTENDS TLC, Functions
ASSUME PrintT(IsInjective([p : {1}, q : {2}]))
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
