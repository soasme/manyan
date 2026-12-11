---- MODULE refine_subst ----
\* A refinement through an instance substituting expressions for its
\* variables: each step is checked through them, primed and not, and the
\* one it does not allow is reported.
EXTENDS Naturals, FiniteSets
VARIABLES s, f
R == INSTANCE RefineInner WITH cnt <- Cardinality(s), flag <- f
Init == s = {} /\ f = FALSE
Next == \/ \E n \in 1..3 : n \notin s /\ s' = s \cup {n} /\ UNCHANGED f
        \/ f' = ~f /\ UNCHANGED s
        \/ s = {1, 2} /\ f /\ s' = {1, 2, 3, 4} /\ UNCHANGED f
Spec == Init /\ [][Next]_<<s, f>>
Refines == R!Spec
====
SPECIFICATION Spec
PROPERTY Refines
