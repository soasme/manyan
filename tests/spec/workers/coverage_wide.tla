---- MODULE coverage_wide ----
\* -coverage on levels the workers expand: each counts in its own process,
\* the search sums the counts as each level ends, and a state the workers
\* give back (Print in an invariant) is counted once, by the search.
\* options: -coverage 1
EXTENDS Naturals, TLC
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Up(v) == v < 25 /\ v' = v + 1
A == Up(x) /\ UNCHANGED <<y, z>>
B == Up(y) /\ UNCHANGED <<x, z>>
C == \/ Up(z) /\ UNCHANGED <<x, y>>
     \/ z = 25 /\ x > y /\ z' = 0 /\ UNCHANGED <<x, y>>
Next == A \/ B \/ C
Inv == (IF x + y + z = 50 THEN PrintT(<<x, y, z>>) ELSE TRUE) /\ x + y + z <= 75
Con == x + y < 45
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT Con
CHECK_DEADLOCK FALSE
