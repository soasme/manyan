\* SANY: test/tla2sany/corpus/let_in.txt, "Conjlist with LET/IN"

---- MODULE conjlist_with_let_in ----
op ==
  /\ LET x == 1 IN 2
  /\ 3
====

