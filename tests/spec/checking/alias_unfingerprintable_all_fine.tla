\* options: -workers 1 -continue
---- MODULE alias_unfingerprintable_all_fine ----
\* Also where the record names every variable, with values it can fingerprint.
EXTENDS Naturals
VARIABLES x, w
Init == x = 0 /\ w = {}
Next == x < 3 /\ x' = x + 1 /\ w' = IF x = 0 THEN w ELSE {Nat}
Al == [x |-> x, w |-> x, y |-> w]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
