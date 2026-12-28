---- MODULE empty_product_unsized_walked ----
\* Enumerating it asks the factors in turn, and fails at the infinite one,
\* though a later one is empty (#1412).
EXTENDS Naturals
Positive == Nat \ {0}
ASSUME \A x \in Positive \X {} : FALSE
====
CHECK_DEADLOCK FALSE
