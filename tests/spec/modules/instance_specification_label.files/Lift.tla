---- MODULE Lift ----
EXTENDS Naturals
CONSTANT rise
VARIABLE floor
Climbs == floor = 0 /\ [][floor < 9 /\ floor' = floor + rise]_floor
====
