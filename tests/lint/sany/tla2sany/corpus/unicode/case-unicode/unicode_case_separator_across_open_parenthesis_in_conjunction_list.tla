\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode CASE Separator Across Open Parenthesis in Conjunction List"

---- MODULE unicode_case_separator_across_open_parenthesis_in_conjunction_list ----
op ≜
  CASE A →
    ∧ (CASE B → C
  □ D → E)
====

