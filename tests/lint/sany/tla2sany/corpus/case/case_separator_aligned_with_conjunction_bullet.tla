\* SANY: test/tla2sany/corpus/case.txt, "CASE Separator Aligned with Conjunction Bullet"

---- MODULE case_separator_aligned_with_conjunction_bullet ----
op ==
  CASE A ->
    /\ CASE B -> C
       [] D -> E
    [] F -> G
====

