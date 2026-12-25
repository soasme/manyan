---- MODULE view_leadsto_hidden ----
\* The only step shares the view of its source but breaks the [] inside the
\* negated ~>: it is no edge of that part, so the property holds.
EXTENDS Integers
VARIABLE side
Left == side = 0
Flip == side' = 1 - side
Run == Left /\ [][Flip]_side /\ WF_side(Flip)
Crosses == (side = 0) ~> (side = 1)
Blind == 0
====
SPECIFICATION Run
PROPERTY Crosses
VIEW Blind
