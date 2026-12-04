\* SANY: test/tla2sany/corpus/unicode/disjlist-unicode.txt, "Nested Unicode Disjlist Terminated by Parentheses"

---- MODULE nested_unicode_disjlist_terminated_by_parentheses ----
op ≜ (
  ∨ 1
  ∨  ∨ 2
     ∨ 3
       )
  ∨ 4
====

