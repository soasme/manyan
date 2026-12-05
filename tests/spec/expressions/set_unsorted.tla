---- MODULE set_unsorted ----
\* TLC sorts a set it makes only once it must, as {1, "a"}, whose elements
\* do not compare, cannot be: x \in S compares each element in turn for
\* equality, S \cup T adds those of T not in S, a product tests its parts.
EXTENDS TLC, Naturals, FiniteSets, Sequences
S == {1, "a"}
ASSUME PrintT(<<1 \in {1, "a"}, 1..1 \in {1..1, Nat}, 1 \in S, 2 \notin S>> = <<TRUE, TRUE, TRUE, FALSE>>)
ASSUME PrintT(<<1 \in (S \cup {1}), 1 \in (S \cup Nat), 1 \in ({} \cup S), 1 \in ((1..0) \cup S)>>)
ASSUME PrintT(<<{1} \in SUBSET S, <<1>> \in Seq(S), <<1, 2>> \in S \X {2}, {1} \in {{1}, S}>>)
ASSUME PrintT(<<Cardinality({} \X {1..1, Nat}), IF 1 \in S THEN 1 ELSE 2>>)
====
