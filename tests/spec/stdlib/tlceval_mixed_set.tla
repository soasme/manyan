---- MODULE tlceval_mixed_set ----
\* semantics: TLC.tla defines TLCEval(v) == v, and {1, "a"} is a set, so
\* 1 \in TLCEval({1, "a"}) is TRUE. TLC normalizes a constant TLCEval
\* argument to keep it, and fails comparing 1 with "a". As TLC:
\* tlceval_mixed_set_tlc.
\* options: -strict
EXTENDS TLC
ASSUME PrintT(1 \in TLCEval({1, "a"}))
====
