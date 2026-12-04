\* SANY: test/tla2sany/corpus/case.txt, "Outer OTHER After CASE in Conjunction List"

---- MODULE outer_other_after_case_in_conjunction_list ----
op ==
  CASE A ->
    /\ CASE B -> C
       [] D -> E
  [] OTHER -> G
====

