\* TLCSet("pause", FALSE) likewise (#1598).
\* options: -deadlock
---- MODULE post_tlcset_pause ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Post == TLCSet("pause", FALSE)
====
INIT Init
NEXT Next
POSTCONDITION Post
