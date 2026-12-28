---- MODULE selectseq_named_operator_not_boolean ----
EXTENDS Sequences, Naturals
Num(e) == e
ASSUME SelectSeq(<<1, 2>>, Num) = <<>>
====
