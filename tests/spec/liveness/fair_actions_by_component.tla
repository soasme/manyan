---- MODULE fair_actions_by_component ----
\* As fair_pairs_by_component with SF in the property, whose []<> is of an
\* action (#275).
EXTENDS Naturals
CONSTANT N
VARIABLE loc
Init == loc = 0
Next == \/ loc = 0 /\ \E l \in 1..N : loc' = l
        \/ loc # 0 /\ loc' = 0
Spec == Init /\ [][Next]_loc /\ WF_loc(Next)
Goal == (\A i \in 1..N : SF_loc(loc = 0 /\ loc' = i)) => []<>(loc = N)
====
CONSTANT N = 13
SPECIFICATION Spec
PROPERTY Goal
