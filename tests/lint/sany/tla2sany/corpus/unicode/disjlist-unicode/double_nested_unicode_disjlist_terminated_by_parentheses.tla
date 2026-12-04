\* SANY: test/tla2sany/corpus/unicode/disjlist-unicode.txt, "Double-Nested Unicode Disjlist Terminated by Parentheses"

---- MODULE double_nested_unicode_disjlist_terminated_by_parentheses ----
op ≜
  ∨ 1
  ∨  ∨ 2 + (
        ∨ 3
        ∨ 4
          )
     ∨ 5
  ∨ 6
====

