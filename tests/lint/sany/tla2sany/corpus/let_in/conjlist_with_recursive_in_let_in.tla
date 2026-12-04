\* SANY: test/tla2sany/corpus/let_in.txt, "Conjlist with RECURSIVE in LET/IN"

---- MODULE conjlist_with_recursive_in_let_in ----
op ==
  /\ LET RECURSIVE f IN P
  /\ Q
====

