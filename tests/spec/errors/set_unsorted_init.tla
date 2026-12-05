---- MODULE set_unsorted_init ----
\* An initial state TLC cannot fingerprint, as it cannot sort a set, it
\* cannot print either: an unexpected exception.
VARIABLE x
Init == x = {1, "a"}
Next == UNCHANGED x
====
INIT Init
NEXT Next
