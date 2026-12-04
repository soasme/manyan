\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode Conjunct Inside Ambiguous Case (GH tlaplus/tlaplus #487)"

---- MODULE unicode_conjunct_inside_ambiguous_case_gh_tlaplus_tlaplus_487 ----
op ≜
  CASE A →
    ∧ CASE B → C
       □ D → E
  □ F → G

op2 ≜
  CASE H →
    ∧ CASE I → J
       □ OTHER → K
  □ L → M

op3 ≜
  CASE N →
    ∧ CASE O → P
       □ Q → R
    ∧ S
  □ T → U
====

