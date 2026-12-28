---- MODULE huge_product_past_set_size ----
\* A product to enumerate fails at -maxSetSize by its intervals, none of them
\* made (#838).
EXTENDS Integers
ASSUME \E x \in (5..900000004) \X {"a", "b"} : x[1] = 5
====
