---- MODULE fingerprint_filter_subset ----
\* (tlc-001) A filter of SUBSET S whose predicate fails, in an initial
\* state: TLC prints the state with the filter unevaluated, then cannot
\* fingerprint it.
\* options: -deadlock
EXTENDS Naturals, Sequences
VARIABLE value
Init == value = {s \in SUBSET {1} : <<>>[1] = 1}
Next == UNCHANGED value
====
INIT Init
NEXT Next
