\* SANY: test/tla2sany/corpus/quantification.txt, "Unbounded Quantification"

---- MODULE unbounded_quantification ----
op == \A x : TRUE
op == \E x, y : FALSE
op == \AA x, y, z : TRUE
op == \EE x, y, z, w : FALSE
====

