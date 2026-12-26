---- MODULE Kettle ----
EXTENDS Naturals
CONSTANT Boil
VARIABLE heat
Cold == heat = 20
Warm == heat < Boil /\ heat' = heat + 40
Life == Cold /\ [][Warm]_heat /\ WF_heat(Warm)
====
