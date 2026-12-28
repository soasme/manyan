\* -simulate num=2 -workers 4: each of TLC's workers generates num
\* behaviors from a seed of its own, so a violation the first worker's two
\* miss is found.
\* options: -simulate num=2 -depth 2 -seed 5 -workers 4
---- MODULE simulate_workers_traces ----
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
