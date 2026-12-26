---- MODULE tlceval_mixed_set_bound ----
\* TLC normalizes TLCEval's argument only where it is a constant outside
\* any binding: not in an operator's parameter, a LET definition or a
\* quantifier's bound name, where it is converted and not normalized.
EXTENDS TLC
Eval(p) == TLCEval(p)
ASSUME PrintT(1 \in Eval({1, "a"}))
ASSUME PrintT(LET s == {1, "a"} IN 1 \in TLCEval(s))
ASSUME PrintT(\A y \in {1} : 1 \in TLCEval({1, "a"}))
====
