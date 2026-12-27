---- MODULE FragPartCup ----
\* `\in` and `\notin` of a whole tuple, record or function of set expressions in a `\cup` of sets `{p1, ..., pn}` of them
\* (PartSetE.cup; Cup8 is violated, its verdict proved too): ref enumerates the union, each member written out with a member kept
\* unevaluated where its set is (Nat), and answers as `=` of two of them does.
\* OutsideCap, OutsideMinus and OutsideFunSet were outside the fragment: a `\cap` or `\` of such sets is PartSetE.cap, PartSetE.minus
\* (FragPartCap), and a set of functions [A -> B] is PartMemE.funSubset (FragPartFun).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Cup1 == <<SUBSET {n}>> \in {<<SUBSET {n, n}>>} \cup {<<{}>>}
Cup2 == <<SUBSET {n}>> \in {<<{}>>} \cup {<<SUBSET {n, n}>>}
Cup3 == <<SUBSET {n}>> \notin {<<{}>>} \cup {<<{n}>>}
Cup4 == [a |-> SUBSET {n}] \in {[a |-> {}]} \cup {[a |-> SUBSET {n}]} \cup {[a |-> Nat]}
Cup5 == [i \in {1, 2} |-> SUBSET {i}] \in {<<1>>} \cup {[j \in {2, 1} |-> SUBSET {j, j}]}
Cup6 == <<Nat>> \notin {<<{}>>} \cup {<<{1}>>}
Cup7 == <<Nat>> \notin ({<<{}>>} \cup {<<{1}>>}) \cup {<<{2}>>}
Cup8 == <<SUBSET {n}>> \in {<<{}>>} \cup {<<{1}>>}
Cup9 == <<{}>> \in {<<{}>>} \cup {}
OutsideCap == <<Nat>> \notin {<<{}>>} \cap {<<{1}>>}
OutsideMinus == <<Nat>> \notin {<<{}>>, <<{1}>>} \ {<<{1}>>}
OutsideFunSet == <<SUBSET {n}>> \in [{1} -> SUBSET (SUBSET {n, 2})]
ASSUME <<SUBSET {1}>> \in {<<{}>>} \cup {<<SUBSET {1, 1}>>}
ASSUME <<SUBSET {1}>> \notin {<<{}>>} \cup {<<SUBSET {2}>>}
====
