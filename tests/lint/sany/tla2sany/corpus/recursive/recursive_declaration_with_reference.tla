\* SANY: test/tla2sany/corpus/recursive.txt, "Recursive Declaration With Reference"

---- MODULE recursive_declaration_with_reference ----
RECURSIVE f(_)
f(x) == f(x)
====

