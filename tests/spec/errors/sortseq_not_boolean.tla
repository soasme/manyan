---- MODULE sortseq_not_boolean ----
\* SortSeq needs a Boolean from its order.
EXTENDS Sequences, TLC, Naturals
First(a, b) == a
ASSUME SortSeq(<<1, 2>>, First) = <<>>
====
