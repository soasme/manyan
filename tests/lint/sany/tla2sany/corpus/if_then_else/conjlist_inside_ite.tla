\* SANY: test/tla2sany/corpus/if_then_else.txt, "Conjlist inside ITE"

---- MODULE conjlist_inside_ite ----
op ==
  IF
    /\ 1
    /\ 2
      THEN 3
      ELSE 4
====

