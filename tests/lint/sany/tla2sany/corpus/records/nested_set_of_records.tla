\* SANY: test/tla2sany/corpus/records.txt, "Nested Set of Records"

---- MODULE nested_set_of_records ----
op == [
  foo : [
    foo : Nat,
    bar : Int,
    baz : Real
  ],
  bar : Int,
  baz : Real
]
====

