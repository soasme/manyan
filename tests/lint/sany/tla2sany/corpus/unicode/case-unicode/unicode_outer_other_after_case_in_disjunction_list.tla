\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode Outer OTHER After CASE in Disjunction List"

---- MODULE unicode_outer_other_after_case_in_disjunction_list ----
op ≜
  CASE A →
    ∨ CASE B → C
       □ D → E
  □ OTHER → G
====

