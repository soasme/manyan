---- MODULE terse_print ----
\* -terse: a value TLC keeps as its definition prints as it is written,
\* where TLC prints it in full otherwise: SUBSET, a filter of such a set, a
\* set of functions or records, \X, UNION, \cup, \cap and \ of such sets,
\* and a function TLC keeps unevaluated. A set or function TLC computes
\* prints in full.
\* options: -terse
EXTENDS Integers, Sequences, FiniteSets, TLC
ASSUME PrintT(SUBSET (1..2))
ASSUME PrintT(SUBSET {1, 2})
ASSUME PrintT(SUBSET {})
ASSUME PrintT(SUBSET SUBSET {1})
ASSUME PrintT({x \in 1..3 : x > 1})
ASSUME PrintT({<<x, y>> \in {1} \X {2} : x < y})
ASSUME PrintT({x * 2 : x \in 1..3})
ASSUME PrintT([{1, 2} -> {3, 4}])
ASSUME PrintT([1..2 -> BOOLEAN])
ASSUME PrintT([a : {1, 2}, b : {3}])
ASSUME PrintT(UNION {{1}, {2}})
ASSUME PrintT(UNION {1..2, {3}})
ASSUME PrintT({1, 2} \X {3, 4})
ASSUME PrintT({1} \X {2} \X {3})
ASSUME PrintT(Seq({1}))
ASSUME PrintT(Nat)
ASSUME PrintT([x \in 1..3 |-> x * 2])
ASSUME PrintT([x \in Nat |-> x * 2])
ASSUME PrintT([<<x, y>> \in {1} \X {2} |-> x])
ASSUME PrintT({1, 2} \cup {3})
ASSUME PrintT((1..2) \cup Nat)
ASSUME PrintT((SUBSET (1..2)) \cup {{7}})
ASSUME PrintT((SUBSET {1, 2}) \ {{}})
ASSUME PrintT((SUBSET {1, 2}) \cap {{1}})
ASSUME PrintT(<<SUBSET {1}, [x \in {1} |-> x]>>)
ASSUME PrintT([a |-> SUBSET {1}])
ASSUME PrintT({SUBSET {1}})
ASSUME PrintT({s \in SUBSET {1, 2, 3} : Cardinality(s) = 2})
ASSUME PrintT({f \in [{1} -> {2, 3}] : f[1] = 2})
ASSUME PrintT({x \in Nat : x < 3})
ASSUME PrintT(SUBSET Nat)
ASSUME PrintT(Nat \X {1})
ASSUME PrintT(SUBSET [a : {1}])
ASSUME PrintT(ToString(SUBSET {1}))
====
