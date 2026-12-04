\* SANY: test/tla2sany/corpus/records.txt, "Record Literal with JList"

---- MODULE record_literal_with_jlist ----
op == [
  foo |->
    /\ 1
    /\ 2,
      bar |->
        \/ 3
        \/ 4
]
====

