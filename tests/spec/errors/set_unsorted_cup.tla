---- MODULE set_unsorted_cup ----
\* S \cup T of a set TLC has not sorted is its elements, then those of T
\* not in S, each compared in turn with those of S for equality.
ASSUME 1 \in ({1, "a"} \cup {2})
====
