---- MODULE property_literal ----
\* A PROPERTY whose definition is a literal: TLC evaluates it on the initial state.
EXTENDS Naturals
VARIABLE light
Init == light = "green"
Next == light' = IF light = "green" THEN "red" ELSE "green"
Cycle == Init /\ [][Next]_light
Label == "crossing"
====
SPECIFICATION Cycle
PROPERTY Label
