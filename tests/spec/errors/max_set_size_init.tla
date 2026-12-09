---- MODULE max_set_size_init ----
\* (tlc-006) Init draws x from a filter of more elements than -maxSetSize:
\* TLC's bound is a Java exception, printed without the positions of the
\* expressions it was evaluating, and without the blank line after them.
\* options: -maxSetSize 100 -deadlock
EXTENDS Naturals
VARIABLE x
Init == x \in {y \in 1..1000 : y > 5}
Next == UNCHANGED x
====
INIT Init
NEXT Next
