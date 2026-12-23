---- MODULE assume_false_first ----
\* The first assumption that fails ends the check: a later one that has no
\* value is never reached.
EXTENDS Naturals
ASSUME 2 > 1
ASSUME 1 > 2
ASSUME <<>>[1] = 0
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
