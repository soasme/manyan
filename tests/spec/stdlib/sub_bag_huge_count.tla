---- MODULE sub_bag_huge_count ----
\* SubBag of a bag with 2147483647 copies fails at once, as TLC, instead of
\* building the counts 1..2147483647 (#1321).
EXTENDS Naturals, TLC, Bags
ASSUME PrintT(SubBag([x \in {1} |-> 2147483647]))
====
