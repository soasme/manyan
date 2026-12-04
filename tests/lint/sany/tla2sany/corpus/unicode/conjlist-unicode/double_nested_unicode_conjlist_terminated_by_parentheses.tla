\* SANY: test/tla2sany/corpus/unicode/conjlist-unicode.txt, "Double-Nested Unicode Conjlist Terminated by Parentheses"

---- MODULE double_nested_unicode_conjlist_terminated_by_parentheses ----
op ≜
  ∧ 1
  ∧  ∧ 2 + (
        ∧ 3
        ∧ 4
          )
     ∧ 5
  ∧ 6
====

