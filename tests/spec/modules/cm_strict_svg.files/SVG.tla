---- MODULE SVG ----
LOCAL INSTANCE Integers
SVGElemToString(elem) == TRUE
NodeOfRingNetwork(cx, cy, r, n, m) == [ x |-> 0, y |-> 0 ]
PointOnLine(from, to, segment) ==
    [x |-> from.x + ((to.x - from.x) \div segment),
     y |-> from.y + ((to.y - from.y) \div segment)]
====
