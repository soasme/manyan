---- MODULE FragPartCap ----
\* `\in` and `\notin` of a whole tuple, record or function of set expressions in a `\cap` or `\` of sets `{p1, ..., pn}` of them
\* (PartSetE.cap, PartSetE.minus; Cap5 and Minus5 are violated, their verdicts proved too): ref enumerates each set, and keeps those
\* members of the first that it finds equal to a member of the second, or finds none equal to, as `=` of two of them does, a member
\* kept unevaluated (Nat) equal to none.
\* OutsideCapFun is a `\cap` of such a set with a `[A -> B]` that ref keeps unevaluated (PartMemE.capFun, minusFun).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Cap1 == <<SUBSET {n}>> \in {<<SUBSET {n}>>, <<{}>>} \cap {<<SUBSET {n, n}>>}
Cap2 == <<Nat>> \notin {<<{}>>} \cap {<<{1}>>}
Cap3 == [a |-> SUBSET {n}] \in ({[a |-> {}]} \cup {[a |-> SUBSET {n}]}) \cap {[a |-> SUBSET {n, n}]}
Cap4 == <<SUBSET {n}>> \notin {<<{}>>, <<{n}>>} \cap {<<{}>>}
Cap5 == <<SUBSET {n}>> \in {<<{}>>} \cap {<<{}>>}
Minus1 == <<SUBSET {n}>> \in {<<SUBSET {n}>>, <<{}>>} \ {<<{}>>}
Minus2 == <<Nat>> \notin {<<{}>>, <<{1}>>} \ {<<{1}>>}
Minus3 == <<SUBSET {n}>> \notin {<<SUBSET {n}>>} \ {<<SUBSET {n, n}>>}
Minus4 == [i \in {1, 2} |-> SUBSET {i}] \in {<<{}, {1}>>, [j \in {2, 1} |-> SUBSET {j, j}]} \ {<<{}>>}
Minus5 == <<SUBSET {n}>> \in {<<SUBSET {n}>>} \ {<<SUBSET {n}>>}
OutsideCapFun == <<SUBSET {n}>> \notin {<<{}>>} \cap [{1} -> SUBSET {1, 2}]
InsideCapFun == <<SUBSET {n}>> \in {<<SUBSET {n}>>, <<{}>>} \cap [{1} -> SUBSET (SUBSET {1, 2, 3})]
OutsideMinusFun == <<SUBSET {n}>> \notin {<<SUBSET {n}>>, <<{}>>} \ [{1} -> SUBSET (SUBSET {1, 2, 3})]
InsideMinusFun == n # 1 => <<SUBSET {n}>> \in {<<SUBSET {n}>>} \ [{1} -> SUBSET (SUBSET {1})]
ASSUME <<SUBSET {1}>> \in {<<SUBSET {1, 1}>>, <<{}>>} \cap {<<SUBSET {1}>>}
ASSUME <<SUBSET {1}>> \notin {<<SUBSET {1}>>} \ {<<SUBSET {1, 1}>>}
====
