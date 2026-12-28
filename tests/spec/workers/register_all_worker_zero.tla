\* options: -workers 4
\* oracle options: -workers 1
\* #1493's review: what only worker 0 counts, expanding states as a worker
\* does, is its alone; no other is given a copy of the count. Nor of what an
\* invariant counted once, on the one state.
---- MODULE register_all_worker_zero ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
Init == x \in 1..20000 /\ d = 0
Count == IF TLCGet("stats").worker = 0 THEN TLCSet(7, TLCGetOrDefault(7, 0) + 1) ELSE TRUE
Next == d < 2 /\ d' = d + 1 /\ x' = x /\ Count
Inv == IF d = 1 /\ x = 1 THEN TLCSet(8, TLCGetOrDefault(8, 0) + 1) ELSE TRUE
Post == LET a == TLCGet("all") IN (7 \in DOMAIN a => Len(a[7]) = 1) /\ (8 \in DOMAIN a => a[8] = <<1>>)
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
