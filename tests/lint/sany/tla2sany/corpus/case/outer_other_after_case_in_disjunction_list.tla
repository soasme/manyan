\* SANY: test/tla2sany/corpus/case.txt, "Outer OTHER After CASE in Disjunction List"

---- MODULE outer_other_after_case_in_disjunction_list ----
op ==
  CASE A ->
    \/ CASE B -> C
       [] D -> E
  [] OTHER -> G
====

