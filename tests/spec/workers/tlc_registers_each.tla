---- MODULE tlc_registers_each ----
\* With -workers 3 each worker has its own registers, as TLC's: what the
\* checker sets before the search (ASSUME, Init) all three get, and each
\* expansion of a state counts in the worker's own. Their sum is the
\* states expanded, however the workers share them; a state that prints,
\* which the search expands again, counts once.
\* options: -workers 3
EXTENDS Naturals, Sequences, TLC
VARIABLES x, y, z
ASSUME TLCSet(1, 0) /\ PrintT(TLCGet("all"))
Init == x = 0 /\ y = 0 /\ z = 0 /\ TLCSet("s:n", 0)
Count == TLCSet(1, TLCGet(1) + 1) /\ TLCSet("s:n", TLCGet("s:n") + 1)
Note == IF x = 7 /\ y = 9 /\ z = 5 THEN PrintT(<<x, y, z>>) ELSE TRUE
Up(v) == v < 19 /\ v' = v + 1
Next == /\ Count /\ Note
        /\ \/ Up(x) /\ UNCHANGED <<y, z>>
           \/ Up(y) /\ UNCHANGED <<x, z>>
           \/ Up(z) /\ UNCHANGED <<x, y>>
Sum(t) == LET S[i \in 0..Len(t)] == IF i = 0 THEN 0 ELSE t[i] + S[i - 1] IN S[Len(t)]
Post == PrintT(<<Len(TLCGet("all")[1]), Sum(TLCGet("all")[1]), Sum(TLCGet("all:named")["s:n"]), TLCGet("stats").worker>>)
====
INIT Init
NEXT Next
POSTCONDITION Post
CHECK_DEADLOCK FALSE
