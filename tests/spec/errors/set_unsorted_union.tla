---- MODULE set_unsorted_union ----
\* UNION of a set of sets TLC combines unsorted: each element in turn,
\* compared for equality with those before it.
ASSUME UNION {{1}, {"a"}} = {}
====
