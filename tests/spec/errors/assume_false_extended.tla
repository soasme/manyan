---- MODULE assume_false_extended ----
\* A false assumption of an extended module is located in that module.
EXTENDS QuorumSize
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
CONSTANT Size = 2
INIT Init
NEXT Next
