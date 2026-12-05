---- MODULE N ----
EXTENDS Naturals, TLC
K == PrintT("K")
f[i \in 1..2] == PrintT(<<"f", i>>)
====
