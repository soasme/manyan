---- MODULE set_unsorted_init_dump ----
\* An initial state TLC cannot fingerprint: the exception is thrown out of
\* TLC, which leaves its dump as it began, unclosed.
\* options: -dump dot states
VARIABLE x
Init == x = {1, "a"}
Next == UNCHANGED x
====
INIT Init
NEXT Next
