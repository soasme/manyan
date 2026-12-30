---- MODULE coverage_always_property ----
\* options: -coverage 1
\* []P is counted at P as the property writes it, not in P's body
EXTENDS Naturals
VARIABLE h
Ok == h \in 0..2
Both == /\ h < 7
        /\ h \in {0, 1, 2}
Init == h = 0
Next == h' = (h + 1) % 3
Always == Ok /\ []Ok /\ []Both /\ [](Ok /\ TRUE)
====
INIT Init
NEXT Next
PROPERTY Always
