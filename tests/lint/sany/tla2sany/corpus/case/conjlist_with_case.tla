\* SANY: test/tla2sany/corpus/case.txt, "Conjlist with CASE"

---- MODULE conjlist_with_case ----
op ==
  /\  CASE 1 -> 2
      [] 3 -> 2
      [] OTHER -> 5
  /\ 6
====

