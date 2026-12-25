---- MODULE Wheel ----
EXTENDS Naturals
CONSTANT Spokes
VARIABLE spoke
Rolls == spoke = 0 /\ [][spoke' = (spoke + 1) % Spokes]_<<spoke, Spokes>>
====
