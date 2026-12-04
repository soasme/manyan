\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator One Column Right of Disjunction Bullet"

---- MODULE case_separator_one_column_right_of_disjunction_bullet ----
op ==
  CASE A ->
    \/ CASE B -> C
       [] D -> E
     [] F -> G
====

