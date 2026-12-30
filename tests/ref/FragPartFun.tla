---- MODULE FragPartFun ----
\* `\in` and `\notin` of a whole tuple, record or function of set expressions in `[A -> B]` (PartMemE.funCore, PartMemE.funSubset):
\* `A` is a set ref enumerates and `B` a set of sets, which ref enumerates (SUBSET {1, 2}, and then so is `[A -> B]`, or not, where it
\* has more functions than ref enumerates), or keeps unevaluated (SUBSET (1..17)); `\in` of a member kept unevaluated (Nat) is `=` of
\* it with a member of `B`, FALSE. Fun5 is violated, its verdict proved too.
\* OutsideSeq is `\in Seq(B)` of a set `B` of sets (PartMemE.seqSubset), OutsideDomain a `[A -> B]` of an `A` it keeps unevaluated.
EXTENDS Naturals, Sequences
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Fun1 == <<SUBSET {n}>> \in [{1} -> SUBSET (SUBSET {n, 2})]
Fun2 == <<SUBSET {n}>> \notin [{1} -> SUBSET (SUBSET {n + 1})]
Fun3 == <<{}, {1}, {2}, {3}, {4}, Nat>> \notin [1..6 -> SUBSET {1, 2, 3, 4}]
Fun4 == <<SUBSET {n}>> \in [{1} -> SUBSET (SUBSET (1..17))]
Fun5 == [a |-> SUBSET {n}] \in [{"a"} -> SUBSET (SUBSET {1, 2})]
Fun6 == [i \in {1, 2} |-> SUBSET {i}] \in [{1, 2} -> SUBSET (SUBSET {1, 2})]
Fun7 == <<{x \in SUBSET {n, 2} : n \in x}>> \in [{1} -> SUBSET (SUBSET {1, 2, 3})]
Fun8 == <<SUBSET {n}, Nat>> \notin [{1, 2} -> SUBSET (SUBSET {1, 2})]
Fun9 == <<SUBSET {n}>> \notin [{1, 2} -> SUBSET (SUBSET {1, 2})]
OutsideSeq == <<SUBSET {n}>> \in Seq(SUBSET {n})
OutsideDomain == <<SUBSET {n}>> \notin [Nat -> SUBSET {n}]
ASSUME <<SUBSET {1}>> \in [{1} -> SUBSET (SUBSET {1, 2})]
ASSUME <<SUBSET {1}>> \notin [{1} -> SUBSET (SUBSET {2})]
====
