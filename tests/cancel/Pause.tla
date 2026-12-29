---- MODULE Pause ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ TLCSet("pause", TRUE) /\ x' = 1
====
