\* SANY: test/tla2sany/corpus/postfix_op.txt, "Nonfix Postfix Operators"

---- MODULE nonfix_postfix_operators ----
op == {
  A!B!^+(x),
  A!B!^*(x),
  A!B!^#(x),
  A!B!'(x)
}
====

