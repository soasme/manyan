\* SANY: test/tla2sany/corpus/unicode/quantification-unicode.txt, "Bounded Quantification"

---- MODULE bounded_quantification ----
op ≜ ∀ x, y ∈ Nat, z ∈ Int, ⟨a, b, c⟩ ∈ Real : FALSE
op ≜ ∃ ⟨x, y⟩ ∈ Nat, a, b ∈ Int : TRUE
====

