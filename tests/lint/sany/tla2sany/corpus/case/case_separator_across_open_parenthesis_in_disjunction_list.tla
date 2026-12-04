\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator Across Open Parenthesis in Disjunction List"

---- MODULE case_separator_across_open_parenthesis_in_disjunction_list ----
op ==
  CASE A ->
    \/ (CASE B -> C
  [] D -> E)
====

