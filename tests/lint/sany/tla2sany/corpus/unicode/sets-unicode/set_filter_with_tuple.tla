\* SANY: test/tla2sany/corpus/unicode/sets-unicode.txt, "Set Filter with Tuple"

---- MODULE set_filter_with_tuple ----
op ≜ {⟨x, y, z⟩ ∈ ℕ × ℤ × ℝ : P(x, y, z)}
====

