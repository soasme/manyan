\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode CASE Separator Aligned with Disjunction Bullet"

---- MODULE unicode_case_separator_aligned_with_disjunction_bullet ----
op ≜
  CASE A →
    ∨ CASE B → C
       □ D → E
    □ F → G
====

