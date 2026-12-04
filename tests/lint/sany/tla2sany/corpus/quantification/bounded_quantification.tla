\* SANY: test/tla2sany/corpus/quantification.txt, "Bounded Quantification"

---- MODULE bounded_quantification ----
op == \A x, y \in Nat, z \in Int, a, b, c \in Real : FALSE
op == \E x, y \in Nat, a, b \in Int : TRUE
====

