---- MODULE set_large_ordered ----
\* Sets of more than 32 elements, built in order, out of order, and with
\* duplicates, come out sorted, each element once.
EXTENDS Integers, FiniteSets, TLC
Ordered == {2 * i : i \in 1..100}
Repeated == {i % 37 : i \in 1..100}
Reversed == {200 - i : i \in 1..100}
Joined == UNION {1..n : n \in 1..40}
Pairs == {<<i, j>> : i \in 1..8, j \in 1..8}
Doubled == {i \div 2 : i \in 1..100}
ASSUME PrintT(<<Cardinality(Ordered), Cardinality(Repeated), Cardinality(Reversed), Cardinality(Joined), Cardinality(Pairs), Cardinality(Doubled)>>)
ASSUME PrintT(<<CHOOSE x \in Ordered : TRUE, CHOOSE x \in Repeated : TRUE, CHOOSE x \in Reversed : TRUE, CHOOSE x \in Doubled : TRUE>>)
ASSUME Ordered = {2 * i : i \in 1..100} /\ Reversed = {i : i \in 100..199}
ASSUME \A x \in Repeated : x \in 0..36
VARIABLE s
Init == s \in {Ordered, Repeated, Reversed}
Next == UNCHANGED s
Spec == Init /\ [][Next]_s
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
