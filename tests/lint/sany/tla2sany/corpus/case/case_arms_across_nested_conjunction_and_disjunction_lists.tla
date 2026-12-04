\* SANY: test/tla2sany/corpus/case.txt, "CASE Arms Across Nested Conjunction and Disjunction Lists"

---- MODULE case_arms_across_nested_conjunction_and_disjunction_lists ----
op ==
  CASE A ->
    /\ CASE B ->
        \/ CASE C -> D
           [] E -> F
      [] G -> H
  [] I -> K
====

