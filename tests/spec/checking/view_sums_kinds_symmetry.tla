---- MODULE view_sums_kinds_symmetry ----
\* Under a VIEW and a SYMMETRY, atoms of different kinds are different states: FALSE and 0,
\* 1 and a string, a string and a model value.
EXTENDS Naturals, TLC
CONSTANT Procs
CONSTANT m
VARIABLES x, p
Init ==
  \/ p \in Procs /\ x = FALSE
  \/ p \in Procs /\ x = 0
  \/ p \in Procs /\ x = 1
  \/ p \in Procs /\ x = 2
  \/ p \in Procs /\ x = 3
  \/ p \in Procs /\ x = "a"
  \/ p \in Procs /\ x = "b"
  \/ p \in Procs /\ x = "c"
  \/ p \in Procs /\ x = "d"
  \/ p \in Procs /\ x = m
  \/ p \in Procs /\ x = TRUE
Next == x' = x /\ p' \in Procs
vars == <<x, p>>
Sym == Permutations(Procs)
====
CONSTANT Procs = {p1, p2}
CONSTANT m = m1
INIT Init
NEXT Next
VIEW vars
SYMMETRY Sym
CHECK_DEADLOCK FALSE
