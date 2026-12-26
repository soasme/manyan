---- MODULE OverrideOpInstSeq ----
\* As OverrideOpInst, but the instance's module mentions the overridden
\* `Seq`: the override is proved of the module ref checks only, not as
\* written (an instance's module must not name an operator constant).
EXTENDS Naturals, Sequences
VARIABLE s
INSTANCE OverrideOpInstSeqN
LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..Cap}
Init == s = <<>>
Next == \E t \in Seq(0..1) : s' = t
Short == Len(s) <= 2 /\ Ok
====
