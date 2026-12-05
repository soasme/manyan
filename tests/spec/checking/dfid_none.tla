---- MODULE dfid_none ----
\* -dfid 1 searches no deeper than the initial states: TLC stops there,
\* failing.
\* options: -dfid 1 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = 1 - x
====
INIT Init
NEXT Next
