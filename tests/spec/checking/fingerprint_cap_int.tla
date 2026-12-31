---- MODULE fingerprint_cap_int ----
\* {1} \cap 2: the error is TLC's fingerprinting the successor, naming the
\* operation and the set it tested the members of (\ is the same).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = IF x < 1 THEN x + 1 ELSE ({1} \cap 2)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
