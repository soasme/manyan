---- MODULE keyword_rcdset_field ----
\* As SANY, a set of records' first field may be TRUE, FALSE, BOOLEAN or
\* STRING: a string, with SANY's warning that it is not the built-in.
\* (make fuzz-lint-oracle seed 1215, from stdlib/finiteset_ops.)
EXTENDS TLC
ASSUME PrintT([FALSE : {1}, b : {2}])
ASSUME \A r \in [TRUE : {7}] : r.TRUE = 7 /\ DOMAIN r = {"TRUE"}
====
