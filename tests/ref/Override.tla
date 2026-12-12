---- MODULE Override ----
\* TLC's overrides of standard operators, Nat <- NatOverride and
\* Seq <- LimitedSeq, read as the definitions written in their place.
EXTENDS Naturals, Sequences
VARIABLE s
NatOverride == 0..2
LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..2}
Init == s = 0
Next == \E i \in Nat : s' = i
TypeOK == s \in Nat
InSeq == <<s, s>> \in Seq(Nat)
====
