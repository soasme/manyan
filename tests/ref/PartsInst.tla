---- MODULE PartsInst ----
EXTENDS Naturals
CONSTANT K
Pair(a) == \E x \in {1} : lab(x) :: <<x, a, K>>
====
