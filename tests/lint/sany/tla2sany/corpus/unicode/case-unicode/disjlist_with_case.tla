\* SANY: test/tla2sany/corpus/unicode/case-unicode.txt, "Disjlist with CASE"

---- MODULE disjlist_with_case ----
op ≜
  ∨  CASE 1 → 2
      □ 3 → 2
      □ OTHER → 5
  ∨ 6
====

