---- MODULE rec_arity_after_definition ----
\* As SANY: an operator defined with other parameters than its RECURSIVE
\* declaration is looked up by the declaration's, and, from its
\* definition on, its body included, applied with the definition's.
\* (make fuzz-lint-oracle seed 1215, from rec_in_let_arity.)
RECURSIVE F(_)
G == F(1)
F(x, y) == F(x)
H == F(1)
A == LET RECURSIVE P(_) Q == P(1) P(x, y) == P(x) IN P(1, 2)
====
