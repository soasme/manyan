---- MODULE record_equals_number ----
\* A record compared with a number is TLC's error naming both.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == [a |-> x] = 1
====
INIT Init
NEXT Next
INVARIANT Inv
