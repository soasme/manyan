---- MODULE set_unsorted_print ----
\* Printing a value, TLC first sorts the sets that make it: an empty
\* product fails on a part it cannot sort.
EXTENDS TLC, Naturals
ASSUME PrintT({} \X UNION {1..1, Nat})
====
