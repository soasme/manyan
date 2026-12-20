---- MODULE recursive_local_hidden_tlc ----
\* SANY exports a LOCAL definition of an operator declared RECURSIVE: Sum is defined twice.
EXTENDS Naturals, M, TLC
Sum(n) == 100
ASSUME PrintT(<<Total, Sum(3)>>)
====
