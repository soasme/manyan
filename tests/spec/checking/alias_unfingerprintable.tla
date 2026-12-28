\* options: -workers 1 -continue
---- MODULE alias_unfingerprintable ----
\* TLC prints a successor it cannot fingerprint by its ALIAS record (#1229).
EXTENDS Naturals
VARIABLES x, w
Init == x = 0 /\ w = {}
Next == x < 3 /\ x' = x + 1 /\ w' = IF x = 0 THEN w ELSE {Nat}
Al == [n |-> x]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
