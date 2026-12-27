---- MODULE OverrideOpInst ----
\* As OverrideOp, in a module with an INSTANCE: the override is proved of
\* the module ref checks, not as written (an operator constant takes a
\* module with no instance).
EXTENDS Naturals, Sequences
VARIABLE s
INSTANCE OverrideOpInstN
LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..Cap}
Init == s = <<>>
Next == \E t \in Seq(0..1) : s' = t
Short == Len(s) <= 2
====
