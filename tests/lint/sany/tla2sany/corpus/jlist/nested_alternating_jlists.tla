\* SANY: test/tla2sany/corpus/jlist.txt, "Nested Alternating Jlists"

---- MODULE nested_alternating_jlists ----
op ==
  /\  \/ 1
      \/ 2
  /\  \/ 3
      \/  /\ 4
          /\ 5
  /\ 6
====

