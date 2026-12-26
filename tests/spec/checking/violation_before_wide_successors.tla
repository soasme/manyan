---- MODULE violation_before_wide_successors ----
\* options: -strict
\* semantics: the behavior to the violation has two states; TLC cannot
\* rebuild it, its crash on the successors of the first.
\* The first successor violates the invariant: the search stops there, before
\* the state's other successors, too many to hold, are made. (#962)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 1 \/ ((\A i \in 1..32 : TRUE \/ TRUE) /\ x' = 2))
Small == x # 1
====
INIT Init
NEXT Next
INVARIANT Small
