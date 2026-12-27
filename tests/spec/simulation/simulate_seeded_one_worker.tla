\* One worker and a seed: the walk, and so the behavior found, is the same
\* every time.
\* options: -simulate num=40 -depth 4 -seed 11
---- MODULE simulate_seeded_one_worker ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E k \in 1..50 : x' = x + k
Small == x < 120
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
