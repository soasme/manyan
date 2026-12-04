\* SANY: test/tla2sany/corpus/records.txt, "Set of Records with JList"

---- MODULE set_of_records_with_jlist ----
op == [
  foo :
    /\ 1
    /\ 2,
      bar :
        \/ 3
        \/ 4
]
====

