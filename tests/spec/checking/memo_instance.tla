---- MODULE memo_instance ----
\* A recursive definition of constant level called with sets through two
\* instances that substitute different constants for its constant: each
\* call its own value. Invariants through instances, and tuples of tuples
\* compared.
EXTENDS Naturals, FiniteSets
VARIABLES s, t
A == INSTANCE MemoInner WITH K <- 1
B == INSTANCE MemoInner WITH K <- 2, s <- t
RECURSIVE Plain(_)
Plain(S) == IF S = {} THEN 0 ELSE LET m == CHOOSE m \in S : TRUE IN m + Plain(S \ {m})
Init == s = {} /\ t = {}
Next == \/ \E n \in 1..3 : A!Grow(n) /\ UNCHANGED t
        \/ \E n \in 1..3 : B!Grow(n) /\ UNCHANGED s
Inv == /\ A!Sum(s) = Plain(s) + Cardinality(s)
       /\ B!Sum(t) = Plain(t) + 2 * Cardinality(t)
       /\ A!Sum(t) = Plain(t) + Cardinality(t)
       /\ \A e \in A!Edges(s) : <<e, <<e[2], e[1]>>>> \notin A!Edges(s) \X A!Edges(s)
====
INIT Init
NEXT Next
INVARIANT Inv
