---- MODULE Inner ----
EXTENDS Naturals
CONSTANT C
Below(k) == \A i \in 1..k : C < 2
f[k \in 1..2] == C
====
