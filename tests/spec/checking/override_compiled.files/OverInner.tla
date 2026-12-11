---- MODULE OverInner ----
EXTENDS Naturals
VARIABLE y
Bound == 2
Step == y < Bound /\ y' = y + 1
====
