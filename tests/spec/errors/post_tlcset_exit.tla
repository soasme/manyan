\* TLCSet("exit", v) needs no worker, so TLC computes it once, and refuses it
\* as a POSTCONDITION (#1598).
\* options: -deadlock
---- MODULE post_tlcset_exit ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Post == TLCSet("exit", FALSE)
====
INIT Init
NEXT Next
POSTCONDITION Post
