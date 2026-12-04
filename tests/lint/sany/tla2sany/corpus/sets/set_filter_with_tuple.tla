\* SANY: test/tla2sany/corpus/sets.txt, "Set Filter with Tuple"

---- MODULE set_filter_with_tuple ----
op == {<<x, y, z>> \in Nat \X Int \X Real : P(x, y, z)}
====

