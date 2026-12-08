---- MODULE dump_action_property_stuttering ----
\* A step violates an action property with a temporal property: as with
\* an invariant, -dump writes the stuttering step of the state expanded.
\* options: -dump states
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
AP == [][x' # 2]_x
P == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY AP
PROPERTY P
