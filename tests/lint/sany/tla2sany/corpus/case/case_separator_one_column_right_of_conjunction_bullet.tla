\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator One Column Right of Conjunction Bullet"

---- MODULE case_separator_one_column_right_of_conjunction_bullet ----
op ==
  CASE A ->
    /\ CASE B -> C
       [] D -> E
     [] F -> G
====

