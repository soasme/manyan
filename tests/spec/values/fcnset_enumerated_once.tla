---- MODULE fcnset_enumerated_once ----
\* A set of function sets is compared, counted and searched more than once:
\* each of its elements is the same whichever time it is enumerated.
EXTENDS Integers, FiniteSets, Sequences, TLC
Seqs(S, n) == UNION {[1..len -> S] : len \in 0..n}
Sets == {[1..n -> {1, 2}] : n \in 0..3}
Same == {[1..n -> {1, 2}] : n \in 0..3}
Other == {[1..n -> {1, 3}] : n \in 0..3}
ASSUME PrintT(<<Cardinality(Sets), Cardinality(UNION Sets), Cardinality(Seqs({1, 2, 3}, 3)), Sets = Same, Sets = Other, Sets \subseteq Sets>>)
ASSUME PrintT(<<CHOOSE f \in UNION Sets : Len(f) = 2, (CHOOSE s \in Sets : Cardinality(s) = 4) = [1..2 -> {1, 2}]>>)
ASSUME \A f \in Seqs({1, 2}, 3) : f \in Seq({1, 2})
ASSUME \A s \in Sets : \A t \in Sets : (s = t) <=> (Cardinality(s) = Cardinality(t))
VARIABLE x
Init == x \in Seqs({1, 2}, 2)
Next == x' \in Seqs({1, 2}, 2) /\ Len(x') <= Len(x) + 1
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
