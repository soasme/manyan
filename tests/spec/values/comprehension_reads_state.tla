---- MODULE comprehension_reads_state ----
\* A comprehension that reads a variable keeps the value of the state it was
\* made in.
EXTENDS Naturals, FiniteSets, TLC
VARIABLES level, kept
S == INSTANCE Shelf WITH Height <- level
Under(h) == {b \in (4..6) \X {FALSE} : b[1] <= h}
Named == LET here == level IN {b \in (4..6) \X {"n"} : b[1] <= here}
Init == level = 3 /\ kept = Under(level)
Next == level < 6 /\ level' = level + 1 /\ kept' = Under(level') \cup Under(level)
Count == PrintT(<<level, Cardinality({b \in S!Books : TRUE}), Cardinality({b \in Named : TRUE}), kept>>)
Grows == [][Cardinality(S!Books') = Cardinality(S!Books) + 1]_level
====
INIT Init
NEXT Next
INVARIANT Count
PROPERTY Grows
CHECK_DEADLOCK FALSE
