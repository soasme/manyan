---- MODULE apply_domain_equality ----
\* TLC looks for an argument in a small domain of another kind comparing
\* each element in turn with it for equality.
EXTENDS Naturals, TLC
f == [x \in {"a", "b"} |-> 1]
ASSUME f[SUBSET (1..7)] = 1
====
