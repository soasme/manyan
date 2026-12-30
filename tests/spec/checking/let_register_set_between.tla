---- MODULE let_register_set_between ----
\* #1697: a LET's name in an action walked reads a register that is set
\* between its reads, and one that prints only the first time: each read
\* after the set sees the new value.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 10) /\ TLCSet(2, 0)
Next == LET v == TLCGet(1) + x
            w == IF TLCGet(2) = 0 THEN IF PrintT("first") /\ TLCSet(2, 1) THEN 0 ELSE 0 ELSE v
        IN /\ x < 3
           /\ PrintT(<<v, w>>)
           /\ PrintT(<<v, w>>)
           /\ TLCSet(1, TLCGet(1) + 1)
           /\ PrintT(<<v, w>>)
           /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
