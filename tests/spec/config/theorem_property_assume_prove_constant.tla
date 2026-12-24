---- MODULE theorem_property_assume_prove_constant ----
\* A constant ASSUME ... PROVE theorem as a PROPERTY: refused as TLC does,
\* not evaluated, as a constant property is, where it crashed (#452).
VARIABLE x
Init == x = 0
Next == x' = x
THEOREM T == ASSUME TRUE PROVE TRUE
====
INIT Init
NEXT Next
PROPERTY T
