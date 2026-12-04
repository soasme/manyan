\* SANY: test/tla2sany/corpus/conjlist.txt, "Nested Conjlist Terminated by Parentheses"

---- MODULE nested_conjlist_terminated_by_parentheses ----
op == (
  /\ 1
  /\  /\ 2
      /\ 3
       )
  /\ 4
====

