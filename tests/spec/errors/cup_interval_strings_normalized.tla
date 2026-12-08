---- MODULE cup_interval_strings_normalized ----
\* S \cup T of S TLC has normalized, counting it: it seeks T's elements in
\* it by comparison, failing in FcnRcdValue.compareTo.
EXTENDS TLC, Naturals, FiniteSets
ASSUME PrintT(LET S == {<<0, 1>>} IN Cardinality(S) + Cardinality(S \cup {[x \in {"a", "b"} |-> 0]}))
====
