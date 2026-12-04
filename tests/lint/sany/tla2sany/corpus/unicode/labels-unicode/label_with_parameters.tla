\* SANY: test/tla2sany/corpus/unicode/labels-unicode.txt, "Label With Parameters"

---- MODULE label_with_parameters ----
op ≜ ∀ a, b ∈ ℕ : lbl(a, b) ∷ P(a, b)
====

