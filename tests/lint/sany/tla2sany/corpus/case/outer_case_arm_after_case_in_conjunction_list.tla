\* SANY: test/tla2sany/corpus/case.txt, "Outer CASE Arm After CASE in Conjunction List"

---- MODULE outer_case_arm_after_case_in_conjunction_list ----
op ==
  CASE A ->
    /\ CASE B -> C
       [] D -> E
  [] F -> G
====

