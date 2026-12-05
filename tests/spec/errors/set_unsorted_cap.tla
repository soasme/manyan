---- MODULE set_unsorted_cap ----
\* S \cap T of a set TLC has not sorted tests each of its elements in T,
\* in order.
EXTENDS Naturals
ASSUME {1, "a"} \cap Nat = {1}
====
