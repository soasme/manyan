---- MODULE tlceval_mixed_set_tlc ----
\* As TLC, TLCEval of a constant set of values that do not compare is
\* refused: it normalizes the set (upstream NormalizationAssume). As
\* -strict: tlceval_mixed_set.
EXTENDS TLC
ASSUME PrintT(1 \in TLCEval({1, "a"}))
====
