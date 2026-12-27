---- MODULE cm_strict_svg ----
\* semantics: the SVG operators TLC overrides unlike their definitions, by
\* their definitions (#1270).
\* options: -strict
EXTENDS Integers, SVG, TLC
ASSUME PrintT(<<SVGElemToString([name |-> "g", attrs |-> [x |-> "1"], children |-> <<>>, innerText |-> ""]), NodeOfRingNetwork(5, 5, 3, 0, 4), PointOnLine([x |-> 0, y |-> 10], [x |-> -7, y |-> 3], 2)>>)
====
