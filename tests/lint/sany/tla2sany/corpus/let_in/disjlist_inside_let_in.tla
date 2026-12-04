\* SANY: test/tla2sany/corpus/let_in.txt, "Disjlist inside LET/IN"

---- MODULE disjlist_inside_let_in ----
op ==
  LET
    x ==
      \/ 1
      \/ 2
        IN 3
====

