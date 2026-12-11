---- MODULE MemoInner ----
EXTENDS Naturals
CONSTANT K
VARIABLE s
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET m == CHOOSE m \in S : TRUE IN m + K + Sum(S \ {m})
Edges(S) == {<<a, b>> \in S \X S : a < b}
Grow(n) == n \notin s /\ s' = s \cup {n}
====
