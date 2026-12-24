---- MODULE bag_in_domain ----
\* BagIn(e, B) is e \in DOMAIN B whatever B's counts, as Bags defines it and
\* TLC since a121004 (its test-model ModuleSemanticsCases): a count of 0 or
\* below, or no number, is in the bag; one outside the domain is not.
EXTENDS Integers, Bags, TLC
ASSUME PrintT(<<BagIn(2, [x \in {2} |-> (-1)]), BagIn(3, [x \in {2} |-> (-1)])>>)
ASSUME PrintT(<<BagIn(2, [x \in {2} |-> 0]), BagIn(3, [x \in {2} |-> 0])>>)
ASSUME PrintT(<<BagIn(2, [x \in {2} |-> TRUE]), BagIn(3, [x \in {2} |-> TRUE])>>)
====
