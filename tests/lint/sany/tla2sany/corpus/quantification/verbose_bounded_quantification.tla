\* SANY: test/tla2sany/corpus/quantification.txt, "Verbose Bounded Quantification"

---- MODULE verbose_bounded_quantification ----
op == \forall x, y \in Nat, z \in Int, a, b, c \in Real : FALSE
op == \exists x, y \in Nat, a, b \in Int : TRUE
====

