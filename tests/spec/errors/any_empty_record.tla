---- MODULE any_empty_record ----
\* TLC refuses to say whether a field set of a record set is empty when it
\* is Any (upstream EmptySetEqAssume).
EXTENDS TLC
ASSUME PrintT([ref : {}] = [n1 : Any, n2 : {}])
====
