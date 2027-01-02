---- MODULE instance_call_memo_log ----
\* A log of 150 records folded and checked through an instance, in 3000 states: its calls come back, as do the arguments.
EXTENDS Naturals, Sequences
VARIABLES n, log
L == INSTANCE Ledger WITH Limit <- 9
Init == n = 0 /\ log = <<>>
Next == /\ n' = (n + 1) % 3000
        /\ log' = IF Len(log) < 150 THEN Append(log, [id |-> Len(log) + 1, amt |-> Len(log) % 7]) ELSE log
Inv == L!Ok(log) /\ L!Total(log) >= 0
====
INIT Init
NEXT Next
INVARIANT Inv
