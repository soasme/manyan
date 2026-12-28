---- MODULE CoverageSubstituted ----
EXTENDS Naturals
VARIABLES a
IInit == a = 0 /\ a < 1
Up == a < 2 /\ a' = a + 1
ISpec == IInit /\ [][Up]_a
====
