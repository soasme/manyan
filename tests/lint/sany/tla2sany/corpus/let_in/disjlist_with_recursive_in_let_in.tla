\* SANY: test/tla2sany/corpus/let_in.txt, "Disjlist with RECURSIVE in LET/IN"

---- MODULE disjlist_with_recursive_in_let_in ----
op ==
  \/ LET RECURSIVE f IN P
  \/ Q
====

