---- MODULE dump_unspecified_stuttering ----
\* A successor leaves y unspecified with a temporal property: as with an
\* invariant, -dump writes the stuttering step of the state expanded.
\* options: -dump states
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ y' = y
        \/ x = 2 /\ x' = 3
Spec == Init /\ [][Next]_<<x, y>>
P == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY P
