\* SANY: test/tla2sany/corpus/records.txt, "Nested Record Literal"

---- MODULE nested_record_literal ----
op == [
  foo |-> [
    foo |-> 1,
    bar |-> 2,
    baz |-> 3
  ],
  bar |-> 2,
  baz |-> 3
]
====

