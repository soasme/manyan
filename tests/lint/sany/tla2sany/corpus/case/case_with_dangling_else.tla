\* SANY: test/tla2sany/corpus/case.txt, "CASE with dangling else"

---- MODULE case_with_dangling_else ----
op ==
  CASE 1 ->
  CASE 2 -> 3
  [] OTHER -> 4
====

