\* SANY: test/tla2sany/corpus/if_then_else.txt, "Conjlist with ITE"

---- MODULE conjlist_with_ite ----
op ==
  /\  IF 1
      THEN 2
      ELSE 3
  /\ 4
====

