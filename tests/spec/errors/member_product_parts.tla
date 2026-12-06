---- MODULE member_product_parts ----
\* S \X T tests a tuple for membership part by part.
EXTENDS Naturals, TLC
ASSUME <<1, 1>> \in [1..3 -> 1..2] \X {1}
====
