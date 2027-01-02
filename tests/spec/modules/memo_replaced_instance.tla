---- MODULE memo_replaced_instance ----
\* A call of an operator the configuration replaces (Seq <- Bounded), made in
\* an instance with a parameter, with a set for an argument, as often as it
\* is asked: each call is the operator's own, whatever instance it is made in.
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT Nodes
Bounded(S) == UNION {[1..len -> S] : len \in 0..Cardinality(Nodes)}
P(N) == INSTANCE memo_replaced_instance_inner WITH Nodes <- N, Limit <- Cardinality(Nodes)
ASSUME PrintT(<<Cardinality(Bounded(Nodes)), Cardinality(Bounded({1})), Cardinality(Bounded({}))>>)
ASSUME PrintT(<<P(Nodes)!Paths, P({1, 2})!Paths, P({})!Paths, P(Nodes)!Paths>>)
ASSUME \A S \in SUBSET Nodes : P(S)!Reach(S)
ASSUME PrintT(P({1, 2})!Sizes)
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
====
CONSTANTS Nodes = {1, 2, 3}
          Seq <- Bounded
SPECIFICATION Spec
