---- MODULE error_property_if_positions ----
\* A temporal PROPERTY with an IF whose branch fails lists that branch's positions, not those of the guard TLC tried first.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x+1 /\ y' = 1-y
Spec == Init /\ [][Next]_<<x,y>> /\ WF_<<x,y>>(Next)
E == []<>(IF x # 0 THEN TRUE ELSE 1 \div x = 1)
====
SPECIFICATION Spec
PROPERTY E
