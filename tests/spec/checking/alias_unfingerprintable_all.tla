\* options: -workers 1 
---- MODULE alias_unfingerprintable_all ----
\* Not where the record names every variable and one holds what it cannot.
EXTENDS Naturals
VARIABLES x, w
Init == x = 0 /\ w = {}
Next == x < 3 /\ x' = x + 1 /\ w' = IF x = 0 THEN w ELSE {Nat}
Al == [x |-> w, w |-> x]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
