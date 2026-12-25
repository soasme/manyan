---- MODULE symmetry_fails_to_evaluate ----
EXTENDS Naturals, TLC
Orbit == CHOOSE p \in {} : TRUE
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
SYMMETRY Orbit
