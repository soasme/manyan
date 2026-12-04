\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator Aligned with Disjunction Bullet"

---- MODULE case_separator_aligned_with_disjunction_bullet ----
op ==
  CASE A ->
    \/ CASE B -> C
       [] D -> E
    [] F -> G
====

