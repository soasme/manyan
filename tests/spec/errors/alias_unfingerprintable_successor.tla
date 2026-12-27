\* A successor TLC cannot fingerprint: with an ALIAS it is printed as made.
\* options: -continue
---- MODULE alias_unfingerprintable_successor ----
EXTENDS Naturals
VARIABLES x, w
Init == x = 0 /\ w = {}
Next == x < 3 /\ x' = x + 1 /\ w' = IF x = 0 THEN w ELSE {Nat}
Next0 == x < 3 /\ x' = x + 1 /\ w' = {Nat}
Al == [n |-> x]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
