\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode Outer CASE Arm After CASE in Disjunction List"

---- MODULE unicode_outer_case_arm_after_case_in_disjunction_list ----
op ≜
  CASE A →
    ∨ CASE B → C
       □ D → E
  □ F → G
====

