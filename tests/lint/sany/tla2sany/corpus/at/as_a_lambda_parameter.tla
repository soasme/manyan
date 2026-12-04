\* SANY: test/tla2sany/corpus/at.txt, "@ as a LAMBDA Parameter"

---- MODULE as_a_lambda_parameter ----
Foo(Op(_)) == Op(0)
op == Foo(LAMBDA @ : 42)
====

