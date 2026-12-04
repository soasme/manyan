\* SANY: test/tla2sany/corpus/unicode/functions-unicode.txt, "Function Literal with Multiple Parameters and Jlist"

---- MODULE function_literal_with_multiple_parameters_and_jlist ----
op ≜ [
  x, y ∈ ℕ, ⟨a, b⟩ \in
    ∧ A
    ∧ B
      ↦
        ∧ A
        ∧ B
            ]
====

