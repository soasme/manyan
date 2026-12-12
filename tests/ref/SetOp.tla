---- MODULE SetOp ----
\* Operators with parameters whose values are sets: LimitedSeq, through
\* the override Seq <- LimitedSeq, and Nbrs, where a set may be.
EXTENDS Naturals, Sequences
VARIABLE s
NatOverride == 0..2
LimitedSeq(S) == [1..2 -> S] \cup [1..1 -> S] \cup {<<>>}
Nbrs(n) == {m \in 0..2 : m # n}
Init == s = <<>>
Next == \E t \in Seq(Nat) : s' = t
TypeOK == s \in Seq(Nat)
Short == Len(s) <= 2
Moves == \A i \in 0..2 : \E j \in Nbrs(i) : j # i
====
