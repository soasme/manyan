\* SANY: test/tla2sany/corpus/conjlist.txt, "Double-Nested Conjlist Terminated by Parentheses"

---- MODULE double_nested_conjlist_terminated_by_parentheses ----
op ==
  /\ 1
  /\  /\ 2 + (
        /\ 3
        /\ 4
          )
      /\ 5
  /\ 6
====

