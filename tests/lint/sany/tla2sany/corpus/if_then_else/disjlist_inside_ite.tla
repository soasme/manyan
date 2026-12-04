\* SANY: test/tla2sany/corpus/if_then_else.txt, "Disjlist inside ITE"

---- MODULE disjlist_inside_ite ----
op ==
  IF
    \/ 1
    \/ 2
      THEN 3
      ELSE 4
====

