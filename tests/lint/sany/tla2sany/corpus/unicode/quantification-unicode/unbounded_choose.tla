\* SANY: test/tla2sany/corpus/unicode/quantification-unicode.txt, "Unbounded CHOOSE"

---- MODULE unbounded_choose ----
op ≜ CHOOSE x : TRUE
op ≜ CHOOSE ⟨x, y, z⟩ : FALSE
====

