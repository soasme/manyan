---- MODULE dfid_workers ----
\* -dfid searches with one worker: TLC refuses more.
\* options: -dfid 10 -workers 2
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
