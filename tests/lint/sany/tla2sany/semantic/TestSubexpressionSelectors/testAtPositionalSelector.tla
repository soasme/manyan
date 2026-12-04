\* SANY: test/tla2sany/semantic/TestSubexpressionSelectors.java, testAtPositionalSelector
---- MODULE testAtPositionalSelector ----
op == \E x \in {0} : x = 0
Foo(Op(_)) == Op(0)
e == Foo(op!@)
====
