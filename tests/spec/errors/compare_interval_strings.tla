---- MODULE compare_interval_strings ----
\* Sorting a set, TLC compares a function over strings with a tuple, whose
\* domain it keeps as an interval: FcnRcdValue.compareTo names the key.
EXTENDS TLC, FiniteSets
ASSUME PrintT(Cardinality({<<0, 1>>, [x \in {"a", "b"} |-> 0]}))
====
