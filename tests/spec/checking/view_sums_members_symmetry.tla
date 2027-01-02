---- MODULE view_sums_members_symmetry ----
\* Under a VIEW and a SYMMETRY, sets and functions whose members sum alike are two states.
EXTENDS Naturals, TLC
CONSTANT Procs
VARIABLES s, f, p
Init == p \in Procs /\ s = {} /\ f = [a |-> {}]
Step ==
  \/ (s' = {1, 4} /\ f' = [a |-> {1, 4}])
  \/ (s' = {2, 3} /\ f' = [a |-> {2, 3}])
  \/ (s' = {{1}, {4}} /\ f' = [a |-> {{1}, {4}}])
  \/ (s' = {{2}, {3}} /\ f' = [a |-> {{2}, {3}}])
  \/ (s' = {<<1>>, <<4>>} /\ f' = [a |-> {<<1>>}])
  \/ (s' = {<<2>>, <<3>>} /\ f' = [a |-> {<<4>>}])
Next == p' \in Procs /\ s = {} /\ Step
vars == <<s, f, p>>
Sym == Permutations(Procs)
====
CONSTANT Procs = {p1, p2}
INIT Init
NEXT Next
VIEW vars
SYMMETRY Sym
CHECK_DEADLOCK FALSE
