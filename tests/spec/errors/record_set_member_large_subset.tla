---- MODULE record_set_member_large_subset ----
EXTENDS Integers
\* A large set in a record set is not listed to print the error (#1457).
ASSUME 1 \in [f : SUBSET (1..30)]
====
