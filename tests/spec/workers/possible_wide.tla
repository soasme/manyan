---- MODULE possible_wide ----
\* _POSSIBLE predicates on levels the workers expand: each counts its
\* witnesses in the worker that evaluates it, and the counts are summed,
\* as TLC sums its workers'. One never witnessed prints them.
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Up(v) == v < 20 /\ v' = v + 1
Next == \/ Up(x) /\ UNCHANGED <<y, z>>
        \/ Up(y) /\ UNCHANGED <<x, z>>
        \/ Up(z) /\ UNCHANGED <<x, y>>
Corner == x = 20 /\ y = 20
Step == x' = x + 1 /\ y = z
Never == x + y + z = 61
====
INIT Init
NEXT Next
_POSSIBLE Corner Step Never
CHECK_DEADLOCK FALSE
