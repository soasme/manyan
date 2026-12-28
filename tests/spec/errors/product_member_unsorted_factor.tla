---- MODULE product_member_unsorted_factor ----
EXTENDS Naturals, TLC
\* A value of the wrong kind tested against a product, record set or function
\* set: TLC sorts its sets to print it, and fails at one it cannot sort (#1457).
F == {1, "a"}
ASSUME PrintT(<<<<1, 2>> \in {} \X F>>)
ASSUME PrintT(1 \notin F \X {})
====
