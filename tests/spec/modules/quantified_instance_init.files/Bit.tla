---- MODULE Bit ----
EXTENDS Naturals
VARIABLE v
Start == v = 0
Moves == [][v' >= v]_v
Whole == Start /\ Moves
====
