\* With -nowarning TLC does not evaluate the conjuncts left once every
\* variable is assigned as formulas: a disjunction among them generates a
\* state for each disjunct that holds, as it does before then.
---- MODULE nowarning_conjuncts_after_assignment ----
\* options: -nowarning
EXTENDS Naturals
VARIABLE step
Begin == step = 2
Move == step' = (step + 3) % 5 /\ (step \in Nat \/ step < 9) /\ \E w \in {"x", "y", "z"} : w # "q"
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
