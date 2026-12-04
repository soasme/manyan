\* SANY: test/tla2sany/corpus/disjlist.txt, "Double-Nested Disjlist Terminated by Parentheses"

---- MODULE double_nested_disjlist_terminated_by_parentheses ----
op ==
  \/ 1
  \/  \/ 2 + (
        \/ 3
        \/ 4
          )
      \/ 5
  \/ 6
====

