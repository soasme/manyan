---- MODULE record_set_past_set_size ----
\* options: -maxSetSize 20
\* A state holding a record set too large to build is printed as written, and
\* TLC cannot fingerprint it (#1063).
VARIABLES x, w
Init == x = [a: {1,2,3}, b: {1,2,3}, c: {1,2,3}] /\ w = 1
Next == UNCHANGED <<x, w>>
====
INIT Init
NEXT Next
