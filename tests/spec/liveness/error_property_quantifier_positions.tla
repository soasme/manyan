---- MODULE error_property_quantifier_positions ----
\* A temporal PROPERTY with a quantifier over a set of states that fails lists the quantifier's positions, not the set's.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x+1 /\ y' = 1-y
Spec == Init /\ [][Next]_<<x,y>> /\ WF_<<x,y>>(Next)
E == []<>(\A i \in {x} : 1 \div i = 1)
====
SPECIFICATION Spec
PROPERTY E
