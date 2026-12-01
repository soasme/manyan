---- MODULE fingerprint_next_module ----
\* A standard-module error inside a function constructor in Next is wrapped
\* in TLC's FingerprintException and exits 75, not 255 (manyan-019).
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = [r \in {1} |-> Head(<<>>)]
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
