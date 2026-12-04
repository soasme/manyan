\* SANY: test/tla2sany/corpus/case.txt, "CASE in jlist with weird indentation"

---- MODULE case_in_jlist_with_weird_indentation ----
op ==
  /\ CASE 1 ->
      /\ 2
      /\ 3
        [] 4 -> 5
  /\ 6
====

