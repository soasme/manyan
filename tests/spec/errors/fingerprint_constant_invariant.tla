---- MODULE fingerprint_constant_invariant ----
\* (found triaging apalache-optimizer-001) A constant invariant whose UNION
\* has a member that is no set: TLC reports it as unable to fingerprint, as
\* it does for 3 \in UNION {v, 1}.
VARIABLE v
Init == v = {}
Next == UNCHANGED v
Inv == 3 \in UNION {1, 2}
====
INIT Init
NEXT Next
INVARIANT Inv
