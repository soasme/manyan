---- MODULE graph_unread_edges ----
\* TLC's Java compares a graph's edges only once it looks at one: not of a
\* graph of no nodes, nor between a node and itself. (#832)
EXTENDS Graphs, TLC, Integers
G(node) == [node |-> node, edge |-> {<<1, 1>>, <<"e", "f">>}]
ASSUME PrintT(<<IsStronglyConnected(G({})), AreConnectedIn(1, 2, G({})), AreConnectedIn(1, 1, G({1, 2}))>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
