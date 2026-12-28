---- MODULE OverrideOp ----
\* Seq <- LimitedSeq, an override of an operator that takes an argument,
\* defined after the definitions that use it: TypeOK and Short hold in the
\* module as written, where Seq(Digit) is LimitedSeq(Digit); Long is false.
EXTENDS Naturals, Sequences
VARIABLE s
Digit == 0..1
Init == s = <<>>
Next == \E t \in Seq(Digit) : s' = t
TypeOK == s \in Seq(Digit)
Short == Len(s) <= 2
Long == Len(s) < 2
LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..2}
====
