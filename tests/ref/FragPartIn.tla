---- MODULE FragPartIn ----
\* `\in` and `\notin` of a whole tuple, record or function of set expressions in a set `{p1, ..., pn}` of them
\* (Core.memPart; Absent is violated, its verdict proved too): ref writes each out and keeps a member unevaluated where its set is, SUBSET {1, 1} enumerated
\* and Nat not. OutsideSet has a \cup of two of them, which PartSetE.cup covers (FragPartCup).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
TupleIn == <<SUBSET {n}>> \in {<<SUBSET {n, n}>>, <<{}>>}
TupleNotIn == <<SUBSET {n}>> \notin {<<SUBSET {n + 1}>>, <<Nat>>}
RecordIn == [a |-> SUBSET {n}, b |-> {}] \in {[b |-> {}, a |-> SUBSET {n, n}]}
FcnIn == [i \in {1, 2} |-> SUBSET {i}] \in {[j \in {2, 1} |-> SUBSET {j, j}], <<1>>}
FcnAsTuple == [i \in {1} |-> SUBSET {n}] \in {<<SUBSET {n, n}>>}
Absent == <<SUBSET {n}>> \in {<<SUBSET {n + 1}>>}
Unevaluated == <<SUBSET {n}, Nat>> \notin {<<SUBSET {n}, {}>>}
OutsideSet == <<SUBSET {n}>> \in {<<SUBSET {n}>>} \cup {<<SUBSET {n}>>}
ASSUME <<SUBSET {1}>> \in {<<SUBSET {1, 1}>>}
ASSUME <<SUBSET {1}>> \notin {<<SUBSET {2}>>}
====
