---- MODULE subseteq_empty_of_non_set ----
EXTENDS Integers, TLC, Graphs
\* {} \subseteq T reads no element of T.
ASSUME PrintT({} \subseteq 1 \X 1)
ASSUME PrintT({} \subseteq [a : 1])
ASSUME PrintT({} \subseteq [1 -> 2])
ASSUME PrintT(LET G == [node |-> 1, edge |-> {}] IN IsDirectedGraph(G))
ASSUME PrintT(IsUndirectedGraph([node |-> 1, edge |-> {}]))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
