---- MODULE coverage_set_cost_liveness ----
\* options: -coverage 1
\* A set's cost is counted as the search enumerates it, not as liveness does
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE x' = 0
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY Live
