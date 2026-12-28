---- MODULE refine_stuttering_unmapped ----
\* The low spec counts by two, one step for the high spec's two.
EXTENDS Naturals, Sequences
VARIABLES y
vars == <<y>>
Init == y = 0
Next == y < 4 /\ y' = y + 2
Spec == Init /\ [][Next]_vars
High == INSTANCE ByOne WITH x <- y
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
