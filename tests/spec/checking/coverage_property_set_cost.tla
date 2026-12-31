---- MODULE coverage_property_set_cost ----
\* options: -coverage 1
\* The set of a \E in an action property costs what TLC takes of it
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Steps == [][\E i \in {0, 1} : x' = i]_x
====
INIT Init
NEXT Next
PROPERTY Steps
