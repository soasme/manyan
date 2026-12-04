\* SANY: test/tla2sany/corpus/functions.txt, "Jlist Inside Function Evaluation"

---- MODULE jlist_inside_function_evaluation ----
op ==
    /\ 1
    /\ f[
        \/ 2
        \/ 3,
        /\ 4
          ]
====

