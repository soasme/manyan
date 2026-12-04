\* SANY: test/tla2sany/corpus/let_in.txt, "Disjlist with INSTANCE in LET/IN"

---- MODULE disjlist_with_instance_in_let_in ----
op ==
  \/ LET M1 == INSTANCE M2 IN P
  \/ Q
====

