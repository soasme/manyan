\* SANY: test/tla2sany/corpus/unicode/functions-unicode.txt, "Jlist Inside Unicode Function Evaluation"

---- MODULE jlist_inside_unicode_function_evaluation ----
op ≜
    ∧ 1
    ∧ f[
        ∨ 2
        ∨ 3,
        ∧ 4
          ]
====

