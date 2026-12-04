\* SANY: test/tla2sany/corpus/quantification.txt, "Mixed Bounded Quantification With Tuples"

---- MODULE mixed_bounded_quantification_with_tuples ----
op == \A x, y \in Nat, <<z>> \in Int, a, b, c \in Real : FALSE
op == \E <<x, y>> \in Nat, a, b \in Int : TRUE
====

