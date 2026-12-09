---- MODULE fingerprint_union_filter ----
\* (tlc-001) UNION of a filter of SUBSET S whose predicate fails, in an
\* initial state: TLC keeps the filter, and the UNION, as they are, fails
\* fingerprinting the state, and again printing it, an unexpected
\* exception.
\* options: -deadlock
EXTENDS Naturals, Sequences
VARIABLE value
Init == value = UNION {s \in SUBSET {1} : <<>>[1] = 1}
Next == UNCHANGED value
====
INIT Init
NEXT Next
