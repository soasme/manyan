\* SANY: test/tla2sany/corpus/let_in.txt, "Conjlist inside LET/IN"

---- MODULE conjlist_inside_let_in ----
op ==
  LET
    x ==
      /\ 1
      /\ 2
        IN 3
====

