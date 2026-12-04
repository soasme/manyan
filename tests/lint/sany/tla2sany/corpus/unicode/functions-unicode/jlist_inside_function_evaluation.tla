\* SANY: test/tla2sany/corpus/unicode/functions-unicode.txt, "Jlist Inside Function Evaluation"

---- MODULE jlist_inside_function_evaluation ----
op ==
    ∧ 1
    ∧ f[
        ∨ 2
        ∨ 3,
        ∧ 4
          ]
====

