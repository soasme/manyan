\* SANY: test/tla2sany/corpus/case.txt, "Conjlist inside CASE"

---- MODULE conjlist_inside_case ----
op ==
  CASE
    /\ 1
    /\ 2
      ->
        /\ 3
        /\ 4
  []
    /\ 5
    /\ 6
      ->
        /\ 7
        /\ 8
  [] OTHER ->
    /\ 7
    /\ 8
====

