---- MODULE refine_stuttering_aux ----
\* A stuttering variable s makes each step two: the first changes only s.
EXTENDS Naturals, Sequences
VARIABLES y, s
vars == <<y, s>>
Init == y = 0 /\ s = 0
Next == y < 4 /\ IF s = 0 THEN s' = 1 /\ UNCHANGED y ELSE s' = 0 /\ y' = y + 2
Spec == Init /\ [][Next]_vars
High == INSTANCE ByOne WITH x <- y + s
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
