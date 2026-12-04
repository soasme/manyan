\* SANY: test/tla2sany/corpus/disjlist.txt, "Nested Disjlist Terminated by Parentheses"

---- MODULE nested_disjlist_terminated_by_parentheses ----
op == (
  \/ 1
  \/  \/ 2
      \/ 3
       )
  \/ 4
====

