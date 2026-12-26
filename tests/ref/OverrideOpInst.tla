---- MODULE OverrideOpInst ----
\* As OverrideOp, in a module with an INSTANCE: the override is proved of
\* the module as written too (the operator constant `Seq` is in scope of the
\* instance, whose module names none).
EXTENDS Naturals, Sequences
VARIABLE s
INSTANCE OverrideOpInstN
LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..Cap}
Init == s = <<>>
Next == \E t \in Seq(0..1) : s' = t
Short == Len(s) <= 2
====
