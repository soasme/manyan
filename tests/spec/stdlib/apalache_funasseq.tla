---- MODULE apalache_funasseq ----
\* FunAsSeq takes a function over 1..len, as Apalache's manual gives it: the
\* capacity bounds len and is not read.
EXTENDS Integers, Apalache
VARIABLE x
Init == x = FunAsSeq([i \in 1..2 |-> i * i], 2, 5)
Next == UNCHANGED x
Inv == x = <<1, 4>>
====
INIT Init
NEXT Next
INVARIANT Inv
