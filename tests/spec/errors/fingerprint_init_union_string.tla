---- MODULE fingerprint_init_union_string ----
\* (tlc-003) UNION over a set holding STRING, in an initial state: TLC
\* cannot fingerprint it, fails again printing it, and reports an
\* unexpected exception.
VARIABLE value
Init == value = UNION {STRING}
Next == UNCHANGED value
====
INIT Init
NEXT Next
