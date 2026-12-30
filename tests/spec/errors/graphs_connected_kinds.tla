---- MODULE graphs_connected_kinds ----
EXTENDS Naturals, TLC, Graphs
ASSUME PrintT(AreConnectedIn(7, "sink", [node |-> {5, 7}, edge |-> {}]))
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
