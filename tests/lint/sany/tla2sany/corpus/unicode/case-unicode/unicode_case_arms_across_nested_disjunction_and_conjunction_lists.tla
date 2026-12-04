\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Unicode CASE Arms Across Nested Disjunction and Conjunction Lists"

---- MODULE unicode_case_arms_across_nested_disjunction_and_conjunction_lists ----
op ≜
  CASE A →
    ∨ CASE B →
        ∧ CASE C → D
           □ E → F
      □ G → H
  □ I → K
====

