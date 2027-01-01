---- MODULE view_sums_spec_symmetry ----
\* Under a VIEW and a SYMMETRY alone, {1, 4} and {2, 3} are two states, though their
\* elements sum alike: the second is reached and breaks the invariant.
EXTENDS Naturals, TLC
CONSTANT Procs
VARIABLES x, p
Init == p \in Procs /\ x = {}
Next == p' \in Procs /\ x = {} /\ (x' = {1, 4} \/ x' = {2, 3})
Inv == x # {2, 3}
vars == <<x, p>>
Sym == Permutations(Procs)
====
CONSTANT Procs = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
VIEW vars
SYMMETRY Sym
CHECK_DEADLOCK FALSE
