---- MODULE set_unsorted_member ----
\* x \in {e1, ..., en} TLC tests on the set it makes, not yet sorted: it
\* compares each element in turn with x for equality, as written.
ASSUME 1 \in {"b", "a"}
====
