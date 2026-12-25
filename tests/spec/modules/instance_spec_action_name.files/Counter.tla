---- MODULE Counter ----
EXTENDS Naturals
CONSTANT inc
VARIABLE c
Tick == c < 20 /\ c' = c + inc
Behaviour == c = 0 /\ [][Tick]_c
====
