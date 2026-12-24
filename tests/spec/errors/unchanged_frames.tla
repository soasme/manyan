---- MODULE unchanged_frames ----
\* An error after UNCHANGED: TLC's nested expressions keep UNCHANGED's
\* argument and each element of a tuple there (#218).
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x>> /\ y' = <<>>[1]
====
INIT Init
NEXT Next
