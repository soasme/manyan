---- MODULE fingerprint_next_record ----
\* A record applied outside its domain in Next fails again when TLC
\* fingerprints the successor, as a tuple index does (manyan-005).
\* options: -deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = [a |-> 1, b |-> 2]["c"]
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
