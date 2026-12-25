---- MODULE view_error_index ----
\* An error of a VIEW on a successor has TLC's empty call stack, not a fingerprint stack.
EXTENDS Integers, Sequences, TLC
VARIABLE floor
Stop(n) == <<"lobby">>[n]
Begin == floor = 1
Tick == floor < 3 /\ floor' = floor + 1
Shape == <<Stop(floor), floor>>
====
INIT Begin
NEXT Tick
VIEW Shape
