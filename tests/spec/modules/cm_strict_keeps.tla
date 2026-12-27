---- MODULE cm_strict_keeps ----
\* semantics: an override of CommunityModules stands under -strict where it
\* agrees with its definition, here one TLC cannot enumerate (#1270).
\* options: -strict
EXTENDS Integers, UndirectedGraphs, TLC
ASSUME PrintT(ConnectedComponents([node |-> {1, 2, 3}, edge |-> {{1, 2}}]))
====
