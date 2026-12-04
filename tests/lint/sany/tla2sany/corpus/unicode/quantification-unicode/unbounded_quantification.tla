\* SANY: test/tla2sany/corpus/unicode/quantification-unicode.txt, "Unbounded Quantification"

---- MODULE unbounded_quantification ----
op ≜ ∀ x : TRUE
op ≜ ∃ x, y : FALSE
op ≜ \AA x, y, z : TRUE
op ≜ \EE x, y, z, w : FALSE
====

