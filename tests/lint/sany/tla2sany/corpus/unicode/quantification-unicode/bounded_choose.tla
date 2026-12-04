\* SANY: test/tla2sany/corpus/unicode/quantification-unicode.txt, "Bounded CHOOSE"

---- MODULE bounded_choose ----
op ≜ CHOOSE x ∈ Nat : TRUE
op ≜ CHOOSE ⟨x, y, z⟩ ∈ S : FALSE
====

