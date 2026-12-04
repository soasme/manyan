\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode CASE Separator Without Outer CASE in Disjunction List"

---- MODULE unicode_case_separator_without_outer_case_in_disjunction_list ----
op ≜
  ∨ CASE A → B
  □ C → D
====

