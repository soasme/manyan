---- MODULE invariant_liveness_level ----
\* An invariant violated in a level the workers expand, past 4096 states,
\* with a temporal property: the search checks the properties on the
\* states before alone, the workers still at the level. TLC's output with one.
\* options: -workers 4
\* oracle options: -workers 1
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ x' = x + 1 /\ UNCHANGED <<y, z>>
        \/ y' = y + 1 /\ UNCHANGED <<x, z>>
        \/ z' = z + 1 /\ UNCHANGED <<x, y>>
\* fair, so that no behaviour among the states searched violates P
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Inv == ~(x = 10 /\ y = 10 /\ z = 10)
P == []<>(x = 0)
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY P
