\* SANY: test/tla2sany/corpus/unicode/conjlist-unicode.txt, "Nested Unicode Conjlist Terminated by Parentheses"

---- MODULE nested_unicode_conjlist_terminated_by_parentheses ----
op ≜ (
  ∧ 1
  ∧  ∧ 2
     ∧ 3
       )
  ∧ 4
====

