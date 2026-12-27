\* The same model and seed with one worker: its num=2 behaviors miss the
\* violation that -workers 4 finds (simulate_workers_traces).
\* miss is found.
\* options: -simulate num=2 -depth 2 -seed 5 
---- MODULE simulate_one_worker_misses ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E k \in 1..50 : x' = k
Missed == x # 46
====
INIT Init
NEXT Next
INVARIANT Missed
CHECK_DEADLOCK FALSE
