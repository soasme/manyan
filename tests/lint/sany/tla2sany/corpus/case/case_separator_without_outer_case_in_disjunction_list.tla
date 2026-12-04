\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator Without Outer CASE in Disjunction List"

---- MODULE case_separator_without_outer_case_in_disjunction_list ----
op ==
  \/ CASE A -> B
  [] C -> D
====

