\* The same for a successor of an initial state: the ALIAS still shows both.
\* options: -continue
---- MODULE alias_unfingerprintable_initial_successor ----
EXTENDS Naturals
VARIABLES x, w
Init == x = 0 /\ w = {}
Next == x < 3 /\ x' = x + 1 /\ w' = IF x = 0 THEN w ELSE {Nat}
Next0 == x < 3 /\ x' = x + 1 /\ w' = {Nat}
Al == [n |-> x]
====
INIT Init
NEXT Next0
CHECK_DEADLOCK FALSE
ALIAS Al
