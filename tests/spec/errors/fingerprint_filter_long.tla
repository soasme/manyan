---- MODULE fingerprint_filter_long ----
\* (tlc-001) A failing filter of a record set too long for one line:
\* printed unevaluated, which TLC's printer keeps on one line.
\* options: -deadlock
EXTENDS Naturals, Sequences
VARIABLE value
Init == value = {record \in [first : {"alpha", "beta"}, second : {"gamma", "delta"}] : <<>>[1] = 1}
Next == UNCHANGED value
====
INIT Init
NEXT Next
