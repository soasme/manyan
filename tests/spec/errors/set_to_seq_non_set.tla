---- MODULE set_to_seq_non_set ----
\* TLC's SetToSeq of a non-set is a Java exception. (#860)
EXTENDS TLC, SequencesExt
VARIABLE v
Start == v = 0
Step == UNCHANGED v
ASSUME PrintT(SetToSeq(8))
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
