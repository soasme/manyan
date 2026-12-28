---- MODULE dfid_tlcget ----
\* -dfid keeps no counts: TLCGet gives -1 for each, as TLC.
\* options: -dfid 10 -workers 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
S == TLCGet("stats")
Inv == PrintT(<<TLCGet("distinct"), TLCGet("generated"), TLCGet("diameter"), TLCGet("queue"), TLCGet("level"),
                S.distinct, S.generated, S.diameter, S.queue, S.initial>>)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
