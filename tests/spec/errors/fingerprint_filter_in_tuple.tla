---- MODULE fingerprint_filter_in_tuple ----
\* (tlc-001) A failing filter of a function set, inside a tuple: printed
\* unevaluated, as a part of the state.
\* options: -deadlock
EXTENDS Naturals, Sequences
VARIABLE value
Init == value = <<{s \in [{1, 2} -> {1}] : <<>>[1] = 1}>>
Next == UNCHANGED value
====
INIT Init
NEXT Next
