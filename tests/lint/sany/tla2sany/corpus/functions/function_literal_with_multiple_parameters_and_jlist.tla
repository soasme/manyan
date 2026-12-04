\* SANY: test/tla2sany/corpus/functions.txt, "Function Literal with Multiple Parameters and Jlist"

---- MODULE function_literal_with_multiple_parameters_and_jlist ----
op == [
  x, y \in Nat, <<a, b>> \in
    /\ A
    /\ B
      |->
        /\ A
        /\ B
            ]
====

