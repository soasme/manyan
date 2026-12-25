---- MODULE SVG ----
\* A stub of CommunityModules' SVG, the operator TLC overrides.
EXTENDS Integers
PointOnLine(from, to, segment) ==
    [x |-> from.x + ((to.x - from.x) \div segment),
     y |-> from.y + ((to.y - from.y) \div segment)]
====
