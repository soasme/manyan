---- MODULE community_overrides_java ----
\* CommunityModules' operators that TLC computes in Java, where their
\* definitions fail or give another value. (soasme/manyan#401)
EXTENDS Integers, TLC, SVG, DyadicRationals, UndirectedGraphs
Net == [node |-> {1,2,3,4}, edge |-> {{1,2}, {2,3}, {4}, {4,9}}]
ASSUME PrintT(PointOnLine([x |-> 2, y |-> 1], [x |-> -13, y |-> -10], 4))
ASSUME PrintT(PointOnLine([x |-> 1, y |-> 1], [x |-> 9, y |-> -9], 0))
ASSUME PrintT(PointOnLine([x |-> 1, y |-> 1], [x |-> 1, y |-> 5], 0))
ASSUME PrintT(Half([num |-> 0, den |-> 4]))
ASSUME PrintT(Half([num |-> -6, den |-> 2]))
ASSUME PrintT(Half([num |-> 1000000, den |-> 1048576]))
ASSUME PrintT(<<AreConnectedIn(1, 3, Net), AreConnectedIn(3, 1, Net), AreConnectedIn(1, 4, Net),
                AreConnectedIn(4, 4, Net), AreConnectedIn(9, 9, Net), AreConnectedIn(4, 9, Net)>>)
ASSUME PrintT(SimplePath(Net))
====
